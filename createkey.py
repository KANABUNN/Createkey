#!/usr/bin/env python3
"""createkey - 無駄に暗号学的に強固なパスワード生成器.

使い方:
    python createkey.py                 # 256 bit 相当 (既定) のパスワードを 1 個
    python createkey.py -n 5 -l 24      # 24 文字を 5 個
    python createkey.py -v              # 内部で何をしているかを全部見せる
    python createkey.py --paranoid -v   # キー連打 + scrypt + 512 bit
    python createkey.py --self-test     # 既知解テストと統計検定

標準ライブラリのみ・Python 3.8 以上 (3.12 - 3.15 で動作確認)。パスワードは標準出力へ 1 行ずつ、
それ以外の表示はすべて標準エラー出力へ出す (パイプやリダイレクトでそのまま使える)。

パイプライン (上から順に通る):
  1. 起動時自己診断 ... SHA-512 / SHA3-512 / BLAKE2b / SHAKE256 / HMAC / scrypt と
     NIST CAVS の HMAC_DRBG 既知解ベクタを照合。1 つでも不一致なら何も出力せず停止。
  2. エントロピー源 ... OS の CSPRNG (信頼の根) に加え、CPU タイミングジッタと
     任意のキーボード打鍵タイミングを「OS 側が壊れていた場合の保険」として混ぜる。
     ジッタ源は NIST SP 800-90B の MCV 推定・RCT・APT で常時監視する。
  3. ヘッジプール ... 保険側の入力を SHAKE256 と BLAKE2b の 2 系統に吸収し、取り出す
     たびに一方向ラチェット。任意で scrypt (256 MiB) によるメモリハード白色化。
  4. DRBG ........... HMAC_DRBG (NIST SP 800-90A) を SHA-512 / SHA3-512 / BLAKE2b-512 の
     3 ハッシュ族で 3 基並べて XOR 合成。どれか 1 基でも健全なら出力は予測不能。
     パスワード毎に全基を新鮮なエントロピーでリシード (予測耐性)。
  5. 連続テスト ..... 同一ブロックの再出現・系統間の一致を検出したら即停止。
  6. 文字選択 ....... ビットマスク + 棄却サンプリングで剰余バイアスなし。
     テーブル参照は定数時間 (CPython なので気休め)。
  7. ポリシー ....... 「各文字種を最低 1 文字」はパスワード全体の棄却で満たし、
     適合集合上の一様性を保つ。エントロピーは包除原理で厳密に計算し、
     目標ビット数に届く最短の長さを自動で選ぶ。
  8. 後始末 ......... 秘密を入れた bytearray は使い終わり次第ゼロ埋め (ベストエフォート)。

正直なところ、安全性を実際に担っているのは「OS の CSPRNG」「十分な長さ」
「偏りのない文字選択」の 3 点だけで、残りは保険か気休めである。だから「無駄に」。
"""

from __future__ import annotations

import argparse
import collections
import contextlib
import hashlib
import hmac
import itertools
import math
import os
import platform
import string
import struct
import sys
import threading
import time
from typing import Callable, Iterator, List, Optional, Sequence, Tuple

__version__ = "1.0.0"

DEFAULT_TARGET_BITS = 256          # 既定の目標エントロピー [bit]
PARANOID_TARGET_BITS = 512         # --paranoid 時の目標 [bit]
WEAK_WARNING_BITS = 128            # これを下回る長さが指定されたら警告する
MAX_LENGTH = 4096
KEYBOARD_DEFAULT_KEYSTROKES = 64
SCRYPT_LOG2_N = 18                 # N = 2^18, r = 8 → 128 * r * N = 256 MiB
SCRYPT_R = 8
SCRYPT_P = 1
SCRYPT_MAXMEM = 1 << 29            # 512 MiB まで許可
STAT_P_MIN = 1e-4                  # 統計検定の合格域は [1e-4, 1 - 1e-4]
UNIVERSE_AGE_LOG10_YEARS = math.log10(1.38e10)

UPPER = string.ascii_uppercase
LOWER = string.ascii_lowercase
DIGITS = string.digits
SYMBOLS = string.punctuation       # ASCII 記号 32 種
AMBIGUOUS = "0O1lI|`'\""           # 見間違えやすい文字

# 3 基の DRBG が使うハッシュ族: SHA-2 (Merkle-Damgard) / SHA-3 (Keccak スポンジ) / BLAKE2 (ARX)
DRBG_FAMILIES = (("sha512", "SHA-512"), ("sha3_512", "SHA3-512"), ("blake2b", "BLAKE2b-512"))


# =============================================================================
# 0. 例外と小道具
# =============================================================================


class CreatekeyError(Exception):
    """利用者に表示して終了するエラー。"""


class SelfTestError(CreatekeyError):
    """既知解テストの不一致。暗号プリミティブを信用できないので何も出力せず止まる。"""


class HealthTestError(CreatekeyError):
    """乱数系の連続テストで致命的な異常を検出した。何も出力せず止まる。"""


def wipe(buffer: Optional[bytearray]) -> None:
    """bytearray をその場でゼロ埋めする。

    CPython の bytes / int / str は不変で消せず、ハッシュ関数の内部状態にも手が
    届かないので、あくまでベストエフォート。それでも自前で確保した秘密のバッファは
    使い終わり次第消す、という作法だけは守る。
    """
    if buffer:
        buffer[:] = bytes(len(buffer))


def _absorb(hasher, *parts) -> None:
    """各要素を 8 バイトの長さ前置き付きで流し込む (連結の曖昧さを消すドメイン分離)。"""
    for part in parts:
        hasher.update(struct.pack(">Q", len(part)))
        hasher.update(part)


def ct_lookup(table: bytes, index: int) -> int:
    """table[index] を、秘密の添字に依存しないメモリアクセスで取り出す。

    全要素を走査し、一致した位置だけマスク 0xFF で拾う定数時間 select の定石。
    キャッシュタイミング攻撃への対策だが、CPython 自体が定数時間ではないので気休め。
    """
    if len(table) > 256:
        raise ValueError("ct_lookup のテーブルは 256 要素まで")
    result = 0
    for position, value in enumerate(table):
        mask = (((position ^ index) - 1) >> 8) & 0xFF   # position == index のときだけ 0xFF
        result |= value & mask
    return result


# =============================================================================
# 1. 起動時自己診断 (Known Answer Tests)
# =============================================================================

# (名称, 出典, 計算, 期待値)
_HASH_KATS = (
    ('SHA-512("abc")', "NIST 例題 / FIPS 180-4",
     lambda: hashlib.sha512(b"abc").digest(),
     "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
     "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"),
    ('SHA3-512("abc")', "NIST 例題 / FIPS 202",
     lambda: hashlib.sha3_512(b"abc").digest(),
     "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e"
     "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"),
    ('BLAKE2b-512("abc")', "RFC 7693 付録 A",
     lambda: hashlib.blake2b(b"abc").digest(),
     "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1"
     "7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923"),
    ("BLAKE2b-512 (鍵付き)", "BLAKE2 リファレンス実装の KAT",
     lambda: hashlib.blake2b(b"", key=bytes(range(64))).digest(),
     "10ebb67700b1868efb4417987acf4690ae9d972fb7a590c2f02871799aaa4786"
     "b5e996e8f0f4eb981fc214b005f42d2ff4233499391653df7aefcbc13fc51568"),
    ('SHAKE256("", 512 bit)', "NIST 例題 / FIPS 202",
     lambda: hashlib.shake_256(b"").digest(64),
     "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
     "d75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be"),
    ("HMAC-SHA-512 #1", "RFC 4231 4.2",
     lambda: hmac.new(b"\x0b" * 20, b"Hi There", "sha512").digest(),
     "87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cde"
     "daa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854"),
    ("HMAC-SHA-512 #2", "RFC 4231 4.3",
     lambda: hmac.new(b"Jefe", b"what do ya want for nothing?", "sha512").digest(),
     "164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea250554"
     "9758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737"),
    ("scrypt (N=16, r=1, p=1)", "RFC 7914 12 章",
     lambda: hashlib.scrypt(b"", salt=b"", n=16, r=1, p=1, dklen=64),
     "77d6576238657b203b19ca42c18a0497f16b4844e3074ae8dfdffa3fede21442"
     "fcd0069ded0948f8326a753a0fc81f17e8d3e0fb2e0d3628cf35e20c38d18906"),
)

# ライブラリの HMAC を、KAT で検証済みのハッシュから RFC 2104 の定義どおりに
# 組み直した HMAC と突き合わせる (短い鍵と、ブロック長を超える鍵の 2 通り)。
_HMAC_CROSS_CHECK_KEYS = (b"createkey", bytes(range(200)))
_HMAC_CROSS_CHECK_MESSAGE = b"The quick brown fox jumps over the lazy dog"

# NIST CAVS 14.3 の HMAC_DRBG (SHA-512) 既知解ベクタ (Mbed TLS のテストデータ経由)。
# 第 3 欄は EntropyInput(32) || Nonce(16) [|| EntropyInputPR1(32) || EntropyInputPR2(32)]。
# (名称, 予測耐性, 種, 個人化文字列, 追加入力 1, 追加入力 2, 期待出力)
_DRBG_KATS = (
    ("HMAC_DRBG SHA-512 (リシードなし)", False,
     "35049f389a33c0ecb1293238fd951f8ffd517dfde06041d32945b3e26914ba15f7328760be6168e6aa9fb54784989a11",  # noqa: E501
     "", "", "",
     "e76491b0260aacfded01ad39fbf1a66a88284caa5123368a2ad9330ee48335e3c9c9ba90e6cbc9429962d60c1a6661edcfaa31d972b8264b9d4562cf18494128a092c17a8da6f3113e8a7edfcd4427082bd390675e9662408144971717303d8dc352c9e8b95e7f35fa2ac9f549b292bc7c4bc7f01ee0a577859ef6e82d79ef23892d167c140d22aac32b64ccdfeee2730528a38763b24227f91ac3ffe47fb11538e435307e77481802b0f613f370ffb0dbeab774fe1efbb1a80d01154a9459e73ad361108bbc86b0914f095136cbe634555ce0bb263618dc5c367291ce0825518987154fe9ecb052b3f0a256fcc30cc14572531c9628973639beda456f2bddf6"),  # noqa: E501
    ("HMAC_DRBG SHA-512 (個人化文字列 + 追加入力)", False,
     "e97a4631d0a08d549cde8af9a1aae058e3e9585575a726c76a27bc62bed18a4b227221d5fe5a5db9810f9afe56a3ee78",  # noqa: E501
     "94084b11d55e0f9c2ef577741753af66ad7a25b28524b50ea970105c3545e97d",
     "24c81d4773938371b906cf4801957ac22f87432b9c8a84bc5ac04ad5b1cc3f57",
     "c8c878451e2b76577c36393ca253888c1038885bbfdacd8539615a611e2ac00b",
     "761422dea283262998c0ffffefc77de2d395c818b9cf1ac2bcd1153235e0d8b63199c51e195135a75f1f87b454484ecc560c532c7ba5923c9490a423c177453459d81efc38ce2939226043cb733062eae303a009b48ee0cf3c7e40abe2b57a70a6062c669a9fbff20b4c94b4ecbc5f744a80d7be8134359581d441da921737b1329470b214f3e679fb7ad48baf046bac59a36b5770806cdef28cc4a8fd0e049b924c3c9216e00ba63c2ff771d66b7520dd33a85382a84b622717e594e447c919926a5b2e94d490ee626da9df587fed674067917963fd51d383e55730c17a124555e2e46e1395c9920d07dae4d67ffee5c759b6a326eec6d7b3ba6dee012e4807"),  # noqa: E501
    ("HMAC_DRBG SHA-512 (予測耐性モード)", True,
     "3aca6b55561521007c9ece085e9a6635e346fa804335d6ad42ebd6814c017fa8aa7fd3c3dd5d03d9b8efc7f70574581f4cc19fae5a456f8a53a656d23a0b665d6ddf7f43020a5febbb552714e447565d637386b3ab33f78fd9751c7b7e67e1e15f6e50ddc548a1eb5813f6d0d48381bf",  # noqa: E501
     "4bc9a485ec840d377ae4504aa1df41e444c4231687f3d7851c26c275bc687463",
     "b39c43539fdc24343085cbb65b8d36c54732476d781104c355c391a951313a30",
     "b6850edd4622675ef5a507eab911e249d63fcf62f330cc8a16bb2ccc5858de5d",
     "546664042bef33064da28a5718f2c2e5f72d7725e3fbe87ad2ee90fbfe6c114ed36440fbbccf29698b4360bc4ad74650de13825838106adc53002bc389ee900691649b972f3187b84d05cecc8fd034497dd99c6c997d1914b4ef838d84abf23fae7f3ac9efdcdc04c003ac642c5126b00f9f24bf1431a4f19ef0b5f3d230aab3fdf091ba31b7ddcacdf2566f2cfab30f55b3123e733829b697b7c8b248420ab98ba6f11b017175256368e8d8361102c9e6d57386becbeabda092dd57aec65bc20ebee78eea7294571e168c454066d256b81bb8b7bb469207a18ebedbb4348fbe97a4d86d2bd095c41f6de59aa0800e131e98181886a2633cdcc550914d83b327"),  # noqa: E501
)


def reference_hmac(hash_name: str, key: bytes, message: bytes) -> bytes:
    """RFC 2104 の定義どおりに組み立てた HMAC (ライブラリ実装との突き合わせ用)。"""
    block_size = hashlib.new(hash_name).block_size
    if len(key) > block_size:
        key = hashlib.new(hash_name, key).digest()
    key = key.ljust(block_size, b"\x00")
    inner = hashlib.new(hash_name, bytes(b ^ 0x36 for b in key) + message).digest()
    return hashlib.new(hash_name, bytes(b ^ 0x5C for b in key) + inner).digest()


def _expect(name: str, got, expected) -> None:
    if not hmac.compare_digest(got, expected):
        raise SelfTestError(f"既知解テストが一致しません: {name}")


def run_power_on_self_tests() -> List[Tuple[str, str]]:
    """起動時自己診断。全項目を実行して (名称, 出典) の一覧を返す。不一致なら SelfTestError。"""
    passed = []
    for name, source, compute, expected in _HASH_KATS:
        try:
            got = compute()
        except Exception as exc:     # 例: scrypt を持たない OpenSSL。黙って先へ進まない
            raise SelfTestError(f"既知解テストを実行できません: {name} ({exc})") from None
        _expect(name, got, bytes.fromhex(expected))
        passed.append((name, source))

    message = _HMAC_CROSS_CHECK_MESSAGE
    for hash_name, label in DRBG_FAMILIES:
        for key in _HMAC_CROSS_CHECK_KEYS:
            _expect(f"HMAC-{label}", hmac.new(key, message, hash_name).digest(),
                    reference_hmac(hash_name, key, message))
        passed.append((f"HMAC-{label} (鍵長 2 通り)", "RFC 2104 の定義から独立に再計算"))

    for name, prediction_resistance, seed_hex, pers_hex, add1_hex, add2_hex, out_hex in _DRBG_KATS:
        seed = bytes.fromhex(seed_hex)
        add1, add2 = bytes.fromhex(add1_hex), bytes.fromhex(add2_hex)
        expected = bytes.fromhex(out_hex)
        drbg = HmacDrbg("sha512", seed[:32], seed[32:48], bytes.fromhex(pers_hex))
        try:
            size = len(expected)
            if prediction_resistance:   # 生成要求のたびに新しいエントロピーでリシード
                drbg.reseed(seed[48:80], add1)
                wipe(drbg.generate(size))
                drbg.reseed(seed[80:112], add2)
                got = drbg.generate(size)
            else:                       # CAVS の手順: 1 回目の出力は捨て、2 回目を照合
                wipe(drbg.generate(size, add1))
                got = drbg.generate(size, add2)
            _expect(name, got, expected)
        finally:
            drbg.uninstantiate()
        passed.append((name, "NIST CAVS 14.3"))
    return passed


# =============================================================================
# 2. HMAC_DRBG (NIST SP 800-90A Rev.1 §10.1.2)
# =============================================================================


class HmacDrbg:
    """NIST SP 800-90A Rev.1 の HMAC_DRBG (セキュリティ強度 256 bit で運用)。

    SHA-512 版は NIST CAVS の既知解ベクタで毎回検証する。SHA3-512 / BLAKE2b-512 版は
    SP 800-90A の承認リスト外のハッシュで同じ構成を組んだもの (その HMAC 部分は
    起動時に RFC 2104 の定義から独立に再計算して突き合わせている)。
    """

    SECURITY_STRENGTH_BITS = 256
    MAX_REQUEST_BYTES = (1 << 19) // 8      # 1 回の要求は最大 2^19 bit
    RESEED_INTERVAL = 1 << 48               # リシードなしで許される要求回数
    MAX_INPUT_BYTES = (1 << 35) // 8        # 個人化文字列・追加入力の上限 (2^35 bit)

    def __init__(self, hash_name: str, entropy_input, nonce, personalization=b"") -> None:
        self.hash_name = hash_name
        self.outlen = hashlib.new(hash_name).digest_size
        self._check_entropy(entropy_input)
        if len(nonce) * 8 < self.SECURITY_STRENGTH_BITS // 2:
            raise ValueError("nonce がセキュリティ強度の半分に足りません")
        self._check_input(personalization)
        self._key = bytearray(self.outlen)                 # Key = 0x00 00 ... 00
        self._value = bytearray(b"\x01" * self.outlen)     # V   = 0x01 01 ... 01
        self._update(entropy_input, nonce, personalization)
        self.reseed_counter = 1

    def _check_entropy(self, entropy_input) -> None:
        if len(entropy_input) * 8 < self.SECURITY_STRENGTH_BITS:
            raise ValueError("エントロピー入力がセキュリティ強度に足りません")
        self._check_input(entropy_input)

    def _check_input(self, data) -> None:
        if len(data) > self.MAX_INPUT_BYTES:
            raise ValueError("入力が長すぎます")

    def _mac(self, *parts) -> bytearray:
        mac = hmac.new(self._key, digestmod=self.hash_name)
        for part in parts:
            mac.update(part)
        return bytearray(mac.digest())

    def _set_key(self, new_key: bytearray) -> None:
        wipe(self._key)
        self._key = new_key

    def _set_value(self, new_value: bytearray) -> None:
        wipe(self._value)
        self._value = new_value

    def _update(self, *provided_data) -> None:
        """HMAC_DRBG_Update。provided_data は連結したものとして扱う (全部空なら Null)。"""
        self._set_key(self._mac(self._value, b"\x00", *provided_data))
        self._set_value(self._mac(self._value))
        if not any(len(part) for part in provided_data):
            return
        self._set_key(self._mac(self._value, b"\x01", *provided_data))
        self._set_value(self._mac(self._value))

    def reseed(self, entropy_input, additional_input=b"") -> None:
        self._check_entropy(entropy_input)
        self._check_input(additional_input)
        self._update(entropy_input, additional_input)
        self.reseed_counter = 1

    def generate(self, nbytes: int, additional_input=b"") -> bytearray:
        if not 1 <= nbytes <= self.MAX_REQUEST_BYTES:
            raise ValueError("1 回に要求できるのは 1 ～ 65536 バイトです")
        if self.reseed_counter > self.RESEED_INTERVAL:
            raise HealthTestError("DRBG のリシード間隔を超えました")
        self._check_input(additional_input)
        if len(additional_input):
            self._update(additional_input)
        output = bytearray(nbytes)
        position = 0
        while position < nbytes:
            self._set_value(self._mac(self._value))
            take = min(self.outlen, nbytes - position)
            output[position:position + take] = memoryview(self._value)[:take]
            position += take
        self._update(additional_input)       # 後方安全性: 出力後に内部状態を更新
        self.reseed_counter += 1
        return output

    def uninstantiate(self) -> None:
        wipe(self._key)
        wipe(self._value)


# =============================================================================
# 3. エントロピー源の健全性 (NIST SP 800-90B)
# =============================================================================


def rct_cutoff(min_entropy: float, alpha: float) -> int:
    """反復回数テスト (SP 800-90B §4.4.1) の閾値 C = 1 + ceil(-log2(alpha) / H)。"""
    return 1 + math.ceil(-math.log2(alpha) / min_entropy)


def apt_cutoff(window: int, min_entropy: float, alpha: float) -> int:
    """適応比率テスト (SP 800-90B §4.4.2) の閾値 C = 1 + CRITBINOM(W, 2^-H, 1 - alpha)。

    近似表に頼らず、二項分布の上側確率から厳密に求める。
    """
    p = 2.0 ** -min_entropy
    q = 1.0 - p
    tail = 0.0          # P(X > k)
    k = window
    while k > 0:
        pmf = math.comb(window, k) * p ** k * q ** (window - k)
        if tail + pmf > alpha:
            break
        tail += pmf
        k -= 1
    return 1 + k


def mcv_min_entropy(symbols: Sequence[int]) -> float:
    """最頻値推定 (SP 800-90B §6.3.1) による最小エントロピー [bit/サンプル]。"""
    count = len(symbols)
    if count < 2:
        return 0.0
    p_hat = max(collections.Counter(symbols).values()) / count
    p_upper = min(1.0, p_hat + 2.576 * math.sqrt(p_hat * (1.0 - p_hat) / (count - 1)))
    return max(0.0, -math.log2(p_upper))


class JitterEntropySource:
    """CPU タイミングジッタを集める保険用エントロピー源 (jitterentropy / haveged 風)。

    一定量のメモリ操作にかかる時間を高分解能タイマーで測ると、キャッシュ・割り込み・
    スケジューラなどの影響で揺らぐ。その揺らぎを集める。仕事量は毎回同じで、
    アクセス先のアドレスだけが過去の計測値に応じて変わる (揺らぎを水増ししない)。

    信頼の根はあくまで OS の CSPRNG であり、出力の安全性はこの源に依存しない。
    健全性は NIST SP 800-90B で監視する:
      * 起動時: §6.3.1 の MCV 推定で最小エントロピーを見積もり、想定を下回れば不採用
      * 常時:   §4.4.1 反復回数テスト (RCT) と §4.4.2 適応比率テスト (APT)
    一度でも異常を検出したら、そのバッチを捨て、以後この源は使わない。
    """

    ASSUMED_MIN_ENTROPY = 0.5      # 健全性テストの前提とする値 [bit/サンプル] (保守的)
    ALPHA_LOG2 = 30                # 誤警報率 alpha = 2^-30
    APT_WINDOW = 512               # 非二値の源に対する APT の窓幅
    CALIBRATION_SAMPLES = 4096
    WORK_ROUNDS = 32
    MEMORY_BYTES = 1 << 18         # 256 KiB (L1 には収まらない大きさ)

    def __init__(self, clock: Callable[[], int] = time.perf_counter_ns) -> None:
        self._clock = clock
        self._memory = bytearray(self.MEMORY_BYTES)
        self._walk = 0x9E3779B97F4A7C15
        alpha = 2.0 ** -self.ALPHA_LOG2
        self.rct_cutoff = rct_cutoff(self.ASSUMED_MIN_ENTROPY, alpha)
        self.apt_cutoff = apt_cutoff(self.APT_WINDOW, self.ASSUMED_MIN_ENTROPY, alpha)
        self.healthy = False           # 較正に合格するまでは使わない
        self.failure: Optional[str] = None
        self.granularity_ns = 0
        self.mcv_entropy: Optional[float] = None
        self.samples_accepted = 0
        self._rct_value: Optional[int] = None
        self._rct_run = 0
        self._apt_value: Optional[int] = None
        self._apt_count = 0
        self._apt_index = 0

    def _collect(self, count: int) -> List[int]:
        memory = self._memory
        mask = len(memory) - 1
        clock = self._clock
        rounds = range(self.WORK_ROUNDS)
        walk = self._walk
        deltas = [0] * count
        previous = clock()
        for i in range(count):
            index = walk & mask
            for _ in rounds:
                index = (index * 1103515245 + 12345 + memory[index]) & mask
                memory[index] = (memory[index] + 1) & 0xFF
            now = clock()
            deltas[i] = now - previous
            previous = now
            walk = ((walk ^ deltas[i]) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
        self._walk = walk
        return deltas

    def calibrate(self) -> Optional[bytes]:
        """起動時の較正。合格すれば生データ (直列化済み) を、不合格なら None を返す。"""
        deltas = self._collect(self.CALIBRATION_SAMPLES)
        if min(deltas) < 0:
            return self._reject("タイマーが逆行しました")
        granularity = 0
        for delta in deltas:
            granularity = math.gcd(granularity, delta)
        if granularity == 0:
            return self._reject("タイマーが進みません")
        self.granularity_ns = granularity
        symbols = [delta // granularity for delta in deltas]
        self.mcv_entropy = mcv_min_entropy(symbols)
        if self.mcv_entropy < self.ASSUMED_MIN_ENTROPY:
            return self._reject(f"MCV 推定 {self.mcv_entropy:.2f} bit/サンプルが"
                                f"想定 {self.ASSUMED_MIN_ENTROPY} を下回りました")
        if not self._health(symbols):
            return None
        self.healthy = True
        return self._serialize(deltas)

    def sample(self, count: int) -> Optional[bytes]:
        """count 個集めて連続ヘルステストを通す。異常時・無効時は None。"""
        if not self.healthy:
            return None
        deltas = self._collect(count)
        if min(deltas) < 0:
            return self._reject("タイマーが逆行しました")
        if not self._health([delta // self.granularity_ns for delta in deltas]):
            return None
        return self._serialize(deltas)

    def _health(self, symbols: Sequence[int]) -> bool:
        rct_limit, apt_limit, window = self.rct_cutoff, self.apt_cutoff, self.APT_WINDOW
        for symbol in symbols:
            # RCT: 同じ値の連続 (源の張り付き) を検出
            if symbol == self._rct_value:
                self._rct_run += 1
                if self._rct_run >= rct_limit:
                    return self._fail(f"RCT: 同じ値が {self._rct_run} 回連続しました (閾値 {rct_limit})")
            else:
                self._rct_value, self._rct_run = symbol, 1
            # APT: 窓の先頭の値が窓内で出すぎていないか (エントロピーの大幅な低下) を検出
            if self._apt_index == 0:
                self._apt_value, self._apt_count = symbol, 1
            elif symbol == self._apt_value:
                self._apt_count += 1
                if self._apt_count >= apt_limit:
                    return self._fail(f"APT: 窓 {window} 中に同じ値が {self._apt_count} 回"
                                      f"出現しました (閾値 {apt_limit})")
            self._apt_index = (self._apt_index + 1) % window
        self.samples_accepted += len(symbols)
        return True

    def _fail(self, reason: str) -> bool:
        self.healthy = False
        self.failure = reason
        return False

    def _reject(self, reason: str) -> None:
        self._fail(reason)
        return None

    @staticmethod
    def _serialize(deltas: Sequence[int]) -> bytes:
        return struct.pack(f">{len(deltas)}Q", *deltas)


# =============================================================================
# 4. キーボード打鍵タイミング (任意)
# =============================================================================


def _stdin_is_console() -> bool:
    """標準入力が対話的なコンソールか。

    Windows の isatty() は NUL のような文字デバイスにも True を返すので、
    GetConsoleMode が成功するか (= 本物のコンソール入力か) で判定する。
    """
    try:
        fd = sys.stdin.fileno()
    except (AttributeError, OSError, ValueError):
        return False
    if os.name != "nt":
        return os.isatty(fd)
    import ctypes
    import msvcrt
    from ctypes import wintypes

    try:
        handle = msvcrt.get_osfhandle(fd)
    except OSError:
        return False
    get_console_mode = ctypes.WinDLL("kernel32", use_last_error=True).GetConsoleMode
    get_console_mode.argtypes = (wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD))
    get_console_mode.restype = wintypes.BOOL
    mode = wintypes.DWORD()
    return bool(get_console_mode(handle, ctypes.byref(mode)))


@contextlib.contextmanager
def _raw_console() -> Iterator[Callable[[], str]]:
    """エコーなし・行バッファなしで 1 キーずつ読む関数を貸し出す。"""
    if not _stdin_is_console():
        raise CreatekeyError("--keyboard には対話的なコンソールが必要です"
                             " (Git Bash の mintty では winpty 経由で実行してください)")
    if os.name == "nt":
        import msvcrt

        def read_key() -> str:
            key = msvcrt.getwch()
            if key in ("\x00", "\xe0"):      # 矢印・ファンクションキーは 2 文字で 1 打鍵
                key += msvcrt.getwch()
            return key

        yield read_key
    else:
        import termios
        import tty

        fd = sys.stdin.fileno()
        saved = termios.tcgetattr(fd)
        try:
            tty.setcbreak(fd)

            def read_key() -> str:
                data = os.read(fd, 1)
                if not data:
                    raise CreatekeyError("キー入力が途切れました")
                return data.decode("latin-1")

            yield read_key
        finally:
            termios.tcsetattr(fd, termios.TCSADRAIN, saved)


class KeyboardEntropySource:
    """打鍵の間隔と押されたキーを集める保険用エントロピー源 (PGP や VeraCrypt でおなじみ)。

    人間の打鍵間隔の揺らぎは 1 打鍵あたり 1 bit 程度はあるとされるが、評価には算入しない。
    同じキーの連続 (押しっぱなしのオートリピート) は打鍵数に数えない (記録はする)。
    """

    def __init__(self, read_key: Optional[Callable[[], str]] = None,
                 clock: Callable[[], int] = time.perf_counter_ns, stream=None) -> None:
        self._read_key = read_key
        self._clock = clock
        self._stream = stream if stream is not None else sys.stderr
        self.keystrokes = 0
        self.events = 0

    def collect(self, target: int) -> bytes:
        if self._read_key is not None:
            return self._collect(target, self._read_key)
        with _raw_console() as read_key:
            return self._collect(target, read_key)

    def _collect(self, target: int, read_key: Callable[[], str]) -> bytes:
        record = bytearray()
        last_key: Optional[str] = None
        previous = self._clock()
        self._stream.write("キーボードをでたらめに連打してください (Ctrl+C で中止)\n")
        self._progress(target)
        try:
            while self.keystrokes < target:
                key = read_key()
                now = self._clock()
                if key == "\x03":
                    raise KeyboardInterrupt
                encoded = key.encode("utf-8", "surrogatepass")
                record += struct.pack(">QH", now - previous, len(encoded))
                record += encoded
                previous = now
                self.events += 1
                if key != last_key:
                    self.keystrokes += 1
                    last_key = key
                    self._progress(target)
            return bytes(record)
        finally:
            wipe(record)
            self._stream.write("\n")
            self._stream.flush()

    def _progress(self, target: int) -> None:
        width = 32
        filled = self.keystrokes * width // target
        self._stream.write(f"\r  [{'#' * filled}{'-' * (width - filled)}] {self.keystrokes}/{target}")
        self._stream.flush()


# =============================================================================
# 5. ヘッジプール
# =============================================================================


class HedgePool:
    """OS 以外のエントロピー (ジッタ・打鍵・実行文脈) を溜めるプール。

    * 吸収: 入力をタグ付き・長さ前置きで SHAKE256 (Keccak) と BLAKE2b の 2 系統へ同時に流す
    * 取出: 2 系統の出力の XOR。どちらか一方のハッシュが健全なら取り出し値も健全
    * 前方秘匿: 取り出すたびに一方向ラチェットで状態を作り直す。後から状態が漏れても、
      過去に取り出した値は復元できない
    """

    OUTPUT_BYTES = 64

    def __init__(self) -> None:
        self.absorbed = {}          # タグ → 吸収したバイト数 (表示用)
        self.extractions = 0
        self._rekey(b"")

    def _rekey(self, carry) -> None:
        self._shake = hashlib.shake_256()
        self._blake = hashlib.blake2b(digest_size=self.OUTPUT_BYTES, person=b"createkey.pool")
        for hasher in (self._shake, self._blake):
            _absorb(hasher, b"createkey/hedge-pool/v1", carry)

    def absorb(self, tag: str, data) -> None:
        for hasher in (self._shake, self._blake):
            _absorb(hasher, b"in", tag.encode("ascii"), data)
        self.absorbed[tag] = self.absorbed.get(tag, 0) + len(data)

    def extract(self, label: bytes) -> bytearray:
        output = self._squeeze(b"out", label)
        ratchet = self._squeeze(b"ratchet", b"")
        self._rekey(ratchet)
        wipe(ratchet)
        self.extractions += 1
        return output

    def _squeeze(self, kind: bytes, label: bytes) -> bytearray:
        shake = self._shake.copy()
        _absorb(shake, kind, label)
        blake = self._blake.copy()
        _absorb(blake, kind, label)
        return bytearray(a ^ b for a, b in zip(shake.digest(self.OUTPUT_BYTES), blake.digest()))


def context_bytes() -> bytes:
    """実行文脈 (時刻・PID・アドレス等)。秘密ではないが、同じ状態を再現しにくくする個人化情報。"""
    fields = (time.time_ns(), time.perf_counter_ns(), time.monotonic_ns(), os.getpid(),
              os.getppid(), threading.get_ident(), id(object()))
    return (struct.pack(f">{len(fields)}Q", *fields)
            + f"{platform.platform()}|{sys.version}".encode("utf-8", "replace"))


# =============================================================================
# 6. 連続テストと 3 系統 DRBG
# =============================================================================


class RepeatMonitor:
    """連続出力テスト: 直前と同じブロックが出たら即停止 (FIPS 140-2 §4.9.2 の CRNGT に倣う)。

    比較用に保持するのは出力そのものではなく BLAKE2b のダイジェスト (秘密を手元に残さない)。
    """

    def __init__(self, name: str) -> None:
        self.name = name
        self.checks = 0
        self._previous: Optional[bytes] = None

    def check(self, block) -> None:
        digest = hashlib.blake2b(block, digest_size=32, person=b"createkey.crngt").digest()
        if self._previous is not None and hmac.compare_digest(digest, self._previous):
            raise HealthTestError(f"{self.name}が直前と同一の出力を返しました")
        self._previous = digest
        self.checks += 1


class TripleDrbg:
    """ハッシュ族の異なる HMAC_DRBG 3 基の XOR 合成 (予測耐性つき)。

    各基は OS の CSPRNG から独立に種付けされるので、合成出力は「3 基のうち 1 基でも
    健全なら」予測できない。出力を求められるたびに、全基を OS の新鮮なエントロピー
    (各 512 bit) とヘッジプールからの追加入力でリシードする。
    """

    ENTROPY_BYTES = 64              # 512 bit (セキュリティ強度 256 bit の 2 倍)
    NONCE_BYTES = 32                # 256 bit
    JITTER_SAMPLES_PER_RESEED = 256

    def __init__(self, pool: HedgePool, jitter: Optional[JitterEntropySource] = None,
                 os_random: Callable[[int], bytes] = os.urandom) -> None:
        self._pool = pool
        self._jitter = jitter
        self._os_random = os_random
        self.os_monitor = RepeatMonitor("OS の乱数生成器")
        self.output_monitor = RepeatMonitor("DRBG の合成出力")
        self.reseeds = 0
        self.bytes_generated = 0
        self._drbgs: List[HmacDrbg] = []
        for hash_name, label in DRBG_FAMILIES:
            tag = label.encode("ascii")
            extracted = pool.extract(b"pers/" + tag)
            personalization = bytearray(b"createkey/" + tag + b"/") + extracted
            wipe(extracted)
            try:
                self._drbgs.append(HmacDrbg(hash_name, self._os_bytes(self.ENTROPY_BYTES),
                                            self._os_bytes(self.NONCE_BYTES), personalization))
            finally:
                wipe(personalization)

    def _os_bytes(self, count: int) -> bytes:
        data = self._os_random(count)
        if len(data) != count:
            raise HealthTestError("OS の乱数生成器が要求した量を返しませんでした")
        self.os_monitor.check(data)
        return data

    def _reseed(self) -> None:
        if self._jitter is not None and self._jitter.healthy:
            data = self._jitter.sample(self.JITTER_SAMPLES_PER_RESEED)
            if data is not None:
                self._pool.absorb("jitter", data)
        self._pool.absorb("reseed", struct.pack(">QQ", self.reseeds, time.perf_counter_ns()))
        for drbg, (_, label) in zip(self._drbgs, DRBG_FAMILIES):
            additional = self._pool.extract(b"reseed/" + label.encode("ascii"))
            try:
                drbg.reseed(self._os_bytes(self.ENTROPY_BYTES), additional)
            finally:
                wipe(additional)
        self.reseeds += 1

    def random_bytes(self, count: int) -> bytearray:
        """予測耐性つきで count バイト返す (呼ばれるたびに全基をリシード)。"""
        self._reseed()
        output = bytearray(count)
        blocks: List[bytearray] = []
        try:
            for drbg in self._drbgs:
                block = drbg.generate(count)
                blocks.append(block)
                for i in range(count):
                    output[i] ^= block[i]
            # 2 基が同じ列を出すと XOR で打ち消し合う。あり得ないが、あれば即停止
            for a, b in itertools.combinations(blocks, 2):
                if hmac.compare_digest(a, b):
                    raise HealthTestError("DRBG の 2 系統が同一の出力を返しました")
            self.output_monitor.check(output)
        except BaseException:
            wipe(output)
            raise
        finally:
            for block in blocks:
                wipe(block)
        self.bytes_generated += count
        return output

    def close(self) -> None:
        for drbg in self._drbgs:
            drbg.uninstantiate()


# =============================================================================
# 7. 偏りのない文字選択とポリシー
# =============================================================================


class UniformSampler:
    """[0, n) の一様な整数を、剰余バイアスなし (ビットマスク + 棄却) で取り出す。"""

    def __init__(self, source: Callable[[int], bytearray], refill_bytes: int = 256) -> None:
        self._source = source
        self.refill_bytes = refill_bytes
        self._buffer = bytearray()
        self._position = 0
        self.draws = 0
        self.rejections = 0

    def discard(self) -> None:
        """手元の乱数を捨てる。次の要求は新しく (= リシード済みの) 乱数から始まる。"""
        wipe(self._buffer)
        self._buffer = bytearray()
        self._position = 0

    def _take(self, count: int) -> int:
        if self._position + count > len(self._buffer):
            self.discard()
            self._buffer = self._source(max(self.refill_bytes, count))
        start, end = self._position, self._position + count
        value = int.from_bytes(self._buffer[start:end], "big")
        self._buffer[start:end] = bytes(count)         # 使った乱数はすぐ消す
        self._position = end
        return value

    def below(self, n: int) -> int:
        if n < 1:
            raise ValueError("n は 1 以上")
        if n == 1:
            return 0
        bits = (n - 1).bit_length()
        mask = (1 << bits) - 1
        width = (bits + 7) // 8
        while True:
            self.draws += 1
            candidate = self._take(width) & mask
            if candidate < n:
                return candidate
            self.rejections += 1     # n 以上は捨てて引き直す (mod を取ると偏る)


class Charset:
    """文字種 (クラス) の並び。各文字はちょうど 1 つのクラスに属する。"""

    def __init__(self, classes: Sequence[Tuple[str, str]]) -> None:
        self.classes = [(name, chars) for name, chars in classes if chars]
        self.alphabet = "".join(chars for _, chars in self.classes).encode("ascii")
        self.class_of = bytes(i for i, (_, chars) in enumerate(self.classes) for _ in chars)
        self.sizes = [len(chars) for _, chars in self.classes]
        if not self.alphabet:
            raise CreatekeyError("使える文字が 1 つもありません")
        if len(self.alphabet) > 256:
            raise CreatekeyError("文字の種類が多すぎます")
        if len(set(self.alphabet)) != len(self.alphabet):
            raise CreatekeyError("文字種の間で文字が重複しています")

    def describe(self) -> str:
        return " + ".join(f"{name} {len(chars)}" for name, chars in self.classes)


def build_charset(no_upper: bool = False, no_lower: bool = False, no_digits: bool = False,
                  no_symbols: bool = False, symbols: Optional[str] = None, exclude: str = "",
                  exclude_ambiguous: bool = False) -> Tuple[Charset, List[str]]:
    """オプションから文字種を組み立てる。除外で空になった文字種の名前も返す。"""
    if symbols is None:
        symbols = SYMBOLS
    invalid = sorted(set(symbols) - set(SYMBOLS))
    if invalid:
        raise CreatekeyError(f"--symbols に使えるのは ASCII 記号だけです: {''.join(invalid)!r}")
    symbols = "".join(dict.fromkeys(symbols))          # 重複を除く (順序は保つ)
    removed = set(exclude) | (set(AMBIGUOUS) if exclude_ambiguous else set())
    wanted = []
    if not no_upper:
        wanted.append(("大文字", UPPER))
    if not no_lower:
        wanted.append(("小文字", LOWER))
    if not no_digits:
        wanted.append(("数字", DIGITS))
    if not no_symbols:
        wanted.append(("記号", symbols))
    classes, emptied = [], []
    for name, chars in wanted:
        kept = "".join(c for c in chars if c not in removed)
        if kept:
            classes.append((name, kept))
        else:
            emptied.append(name)
    return Charset(classes), emptied


def count_passwords(sizes: Sequence[int], length: int, require_each: bool) -> int:
    """ポリシーを満たすパスワードの総数を包除原理で厳密に数える。"""
    total_chars = sum(sizes)
    if not require_each:
        return total_chars ** length
    total = 0
    for mask in range(1 << len(sizes)):
        missing = sum(size for i, size in enumerate(sizes) if mask >> i & 1)
        sign = -1 if bin(mask).count("1") % 2 else 1
        total += sign * (total_chars - missing) ** length
    return total


def entropy_bits(sizes: Sequence[int], length: int, require_each: bool) -> float:
    """適合集合上の一様分布のエントロピー log2|S| [bit]。"""
    count = count_passwords(sizes, length, require_each)
    return math.log2(count) if count > 0 else 0.0


def acceptance_probability(sizes: Sequence[int], length: int, require_each: bool) -> float:
    """一様に引いた文字列がポリシーを満たす確率 (全体棄却の効率)。"""
    if not require_each:
        return 1.0
    return 2.0 ** (entropy_bits(sizes, length, True) - length * math.log2(sum(sizes)))


def choose_length(sizes: Sequence[int], target_bits: float, require_each: bool) -> int:
    """目標エントロピーに届く最短の長さ。"""
    length = len(sizes) if require_each else 1
    while entropy_bits(sizes, length, require_each) < target_bits:
        length += 1
        if length > MAX_LENGTH:
            raise CreatekeyError(f"{MAX_LENGTH} 文字以内では目標 {target_bits:g} bit に届きません")
    return length


class PasswordGenerator:
    """ポリシーを満たすパスワード全体の中から一様に 1 つ選ぶ。

    「各文字種を最低 1 文字」を、足りない文字種を後から差し込むやり方で満たすと
    分布が偏る。ここでは全体を一様に引き、満たさなければ丸ごと捨てて引き直す。
    """

    def __init__(self, charset: Charset, sampler: UniformSampler, length: int,
                 require_each: bool = True) -> None:
        if require_each and length < len(charset.sizes):
            raise CreatekeyError(f"長さ {length} では {len(charset.sizes)} 種類の文字種を"
                                 "すべて含められません")
        if acceptance_probability(charset.sizes, length, require_each) < 1e-6:
            raise CreatekeyError("この条件ではポリシーを満たすパスワードがほとんど作れません")
        self.charset = charset
        self.sampler = sampler
        self.length = length
        self.require_each = require_each
        self.generated = 0
        self.policy_rejections = 0

    def generate(self, fresh: bool = True) -> bytearray:
        """1 個生成する。fresh=True なら毎回新しくリシードした乱数から作る。"""
        alphabet, class_of = self.charset.alphabet, self.charset.class_of
        size = len(alphabet)
        every_class = (1 << len(self.charset.sizes)) - 1
        while True:
            if fresh:
                self.sampler.discard()
            password = bytearray(self.length)
            seen = 0
            for i in range(self.length):
                index = self.sampler.below(size)
                password[i] = ct_lookup(alphabet, index)
                seen |= 1 << ct_lookup(class_of, index)
            if not self.require_each or seen == every_class:
                self.generated += 1
                return password
            wipe(password)
            self.policy_rejections += 1


# =============================================================================
# 8. 統計検定 (--self-test)
# =============================================================================


def _gammaincc(a: float, x: float) -> float:
    """正則化上側不完全ガンマ関数 Q(a, x) (級数展開と Lentz 法の連分数)。"""
    if x <= 0:
        return 1.0
    log_prefactor = -x + a * math.log(x) - math.lgamma(a)
    if x < a + 1:
        term = total = 1.0 / a
        denominator = a
        for _ in range(100000):
            denominator += 1
            term *= x / denominator
            total += term
            if abs(term) < abs(total) * 1e-16:
                break
        return max(0.0, 1.0 - total * math.exp(log_prefactor))
    tiny = 1e-300
    b = x + 1 - a
    c = 1 / tiny
    d = 1 / b
    h = d
    for i in range(1, 100000):
        an = -i * (i - a)
        b += 2
        d = an * d + b
        d = tiny if abs(d) < tiny else d
        c = b + an / c
        c = tiny if abs(c) < tiny else c
        d = 1 / d
        delta = d * c
        h *= delta
        if abs(delta - 1) < 1e-16:
            break
    return math.exp(log_prefactor) * h


def chi2_sf(statistic: float, dof: int) -> float:
    """カイ二乗分布の上側確率。"""
    return _gammaincc(dof / 2.0, statistic / 2.0)


def run_statistical_tests(drbg: TripleDrbg) -> List[Tuple[str, float, bool]]:
    """(検定名, p 値, 出来すぎも不合格にするか) の一覧を返す。"""
    results: List[Tuple[str, float, bool]] = []

    data = bytearray()
    for _ in range(16):                                  # 1 MiB
        chunk = drbg.random_bytes(65536)
        data += chunk
        wipe(chunk)
    try:
        n_bits = len(data) * 8
        value = int.from_bytes(data, "big")
        ones = bin(value).count("1")
        statistic = abs(2 * ones - n_bits) / math.sqrt(n_bits)
        results.append(("頻度検定 (SP 800-22 monobit, 1 MiB)",
                        math.erfc(statistic / math.sqrt(2)), False))
        pi = ones / n_bits
        if abs(pi - 0.5) >= 2 / math.sqrt(n_bits):
            p_runs = 0.0
        else:
            transitions = bin((value ^ (value >> 1)) & ((1 << (n_bits - 1)) - 1)).count("1")
            runs = transitions + 1
            p_runs = math.erfc(abs(runs - 2 * n_bits * pi * (1 - pi))
                               / (2 * math.sqrt(2 * n_bits) * pi * (1 - pi)))
        results.append(("連の検定 (SP 800-22 runs, 1 MiB)", p_runs, False))
        expected = len(data) / 256
        statistic = sum((data.count(v) - expected) ** 2 for v in range(256)) / expected
        results.append(("バイト値の一様性 (カイ二乗, 自由度 255)", chi2_sf(statistic, 255), True))
        del value
    finally:
        wipe(data)

    sampler = UniformSampler(drbg.random_bytes, refill_bytes=65536)
    symbols, per_symbol = len(UPPER + LOWER + DIGITS + SYMBOLS), 2000
    counts = [0] * symbols
    for _ in range(symbols * per_symbol):
        counts[sampler.below(symbols)] += 1
    sampler.discard()
    statistic = sum((c - per_symbol) ** 2 for c in counts) / per_symbol
    results.append((f"文字選択の一様性 ({symbols} 種, 自由度 {symbols - 1})",
                    chi2_sf(statistic, symbols - 1), True))

    # 小さな例で「ポリシー適合集合上で一様」を全数照合: 英字 abc + 数字 12, 長さ 3
    charset = Charset([("英字", "abc"), ("数字", "12")])
    length, per_password = 3, 200
    universe = count_passwords(charset.sizes, length, True)
    brute = [bytes(t) for t in itertools.product(charset.alphabet, repeat=length)
             if any(c in b"abc" for c in t) and any(c in b"12" for c in t)]
    generator = PasswordGenerator(charset, UniformSampler(drbg.random_bytes, 65536), length)
    seen = collections.Counter()
    for _ in range(universe * per_password):
        password = generator.generate(fresh=False)
        seen[bytes(password)] += 1
        wipe(password)
    if len(brute) != universe or set(seen) != set(brute):
        p_policy = 0.0
    else:
        statistic = sum((seen[p] - per_password) ** 2 for p in brute) / per_password
        p_policy = chi2_sf(statistic, universe - 1)
    results.append((f"ポリシー適合集合上の一様性 (全 {universe} 通りを照合)", p_policy, True))
    return results


# =============================================================================
# 9. コマンドライン
# =============================================================================


def _say(message: str = "") -> None:
    print(message, file=sys.stderr, flush=True)


def _harden_process() -> None:
    """コアダンプにパスワードが残らないようにする (POSIX のみ。Windows では何もしない)。"""
    try:
        import resource
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    except (ImportError, ValueError, OSError):
        pass


def _positive_int(text: str) -> int:
    try:
        value = int(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"整数を指定してください: {text!r}") from None
    if value < 1:
        raise argparse.ArgumentTypeError(f"1 以上を指定してください: {text!r}")
    return value


def _positive_float(text: str) -> float:
    try:
        value = float(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"数値を指定してください: {text!r}") from None
    if not 0 < value < float("inf"):
        raise argparse.ArgumentTypeError(f"正の数を指定してください: {text!r}")
    return value


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="createkey",
        description="無駄に暗号学的に強固なパスワード生成器 (標準ライブラリのみ)。"
                    "パスワードは標準出力、それ以外は標準エラー出力へ出します。",
        epilog="例: createkey -n 5 / createkey -l 20 --no-symbols / createkey --paranoid -v",
    )
    group = parser.add_argument_group("長さと個数")
    group.add_argument("-l", "--length", type=_positive_int, metavar="N",
                       help="パスワードの長さ (指定すると --bits より優先)")
    group.add_argument("-b", "--bits", type=_positive_float, metavar="BITS",
                       help=f"目標エントロピー [bit]。既定 {DEFAULT_TARGET_BITS} "
                            f"(--paranoid 時 {PARANOID_TARGET_BITS})")
    group.add_argument("-n", "--count", type=_positive_int, default=1, metavar="N",
                       help="生成する個数 (既定 1)")

    group = parser.add_argument_group("文字種")
    group.add_argument("--no-upper", action="store_true", help="英大文字を使わない")
    group.add_argument("--no-lower", action="store_true", help="英小文字を使わない")
    group.add_argument("--no-digits", action="store_true", help="数字を使わない")
    group.add_argument("--no-symbols", action="store_true", help="記号を使わない")
    group.add_argument("-s", "--symbols", metavar="CHARS",
                       help="使う記号を指定 (既定: ASCII 記号 32 種すべて)")
    group.add_argument("-x", "--exclude-ambiguous", action="store_true",
                       help="見間違えやすい文字 0 O 1 l I | ` ' \" を除く")
    group.add_argument("-e", "--exclude", default="", metavar="CHARS", help="除く文字を指定")
    group.add_argument("--allow-missing-class", action="store_true",
                       help="「各文字種を最低 1 文字含む」制約を外す")

    group = parser.add_argument_group("やりすぎ")
    group.add_argument("-k", "--keyboard", nargs="?", const=KEYBOARD_DEFAULT_KEYSTROKES,
                       type=_positive_int, metavar="N",
                       help=f"キー連打のタイミングもエントロピーに混ぜる "
                            f"(既定 {KEYBOARD_DEFAULT_KEYSTROKES} 打鍵)")
    group.add_argument("-m", "--memory-hard", action="store_true",
                       help=f"scrypt (N=2^{SCRYPT_LOG2_N}, r={SCRYPT_R}, 約 256 MiB) で"
                            "ヘッジプールを白色化")
    group.add_argument("-p", "--paranoid", action="store_true",
                       help=f"--keyboard と --memory-hard を有効にし、目標を "
                            f"{PARANOID_TARGET_BITS} bit にする")

    group = parser.add_argument_group("表示")
    verbosity = group.add_mutually_exclusive_group()
    verbosity.add_argument("-v", "--verbose", action="store_true",
                           help="生成パイプラインの中身を詳しく表示")
    verbosity.add_argument("-q", "--quiet", action="store_true", help="パスワード以外は何も表示しない")
    group.add_argument("--self-test", action="store_true", help="既知解テストと統計検定を実行して終了")
    group.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    return parser


def _describe_crack_time(bits: float) -> str:
    """毎秒 10^18 回の総当たりで、全体の半分を試すまでの平均時間。"""
    seconds_log10 = (bits - 1) * math.log10(2) - 18
    years_log10 = seconds_log10 - math.log10(365.25 * 86400)
    if years_log10 >= UNIVERSE_AGE_LOG10_YEARS + 1:
        return (f"平均 10^{years_log10:.0f} 年 "
                f"(宇宙の年齢の 10^{years_log10 - UNIVERSE_AGE_LOG10_YEARS:.0f} 倍)")
    if years_log10 >= 0:
        return f"平均 {10 ** years_log10:.3g} 年"
    return f"平均 {10 ** seconds_log10:.3g} 秒"


def _whiten_with_scrypt(pool: HedgePool) -> float:
    """ヘッジプールの中身を scrypt に通して吸収し直す。所要秒数を返す。

    OS の CSPRNG が健全なら何の足しにもならない。OS 側が壊れていた場合に、保険側の
    エントロピー (ジッタ・打鍵) を総当たりする費用を 1 候補あたり 256 MiB・約 0.5 秒に
    引き上げる、という保険の保険。ソルトは秘密である必要がない (入力が毎回異なる)。
    """
    started = time.perf_counter()
    material = pool.extract(b"memory-hard/input")
    try:
        whitened = hashlib.scrypt(material, salt=b"createkey/memory-hard/v1",
                                  n=1 << SCRYPT_LOG2_N, r=SCRYPT_R, p=SCRYPT_P,
                                  maxmem=SCRYPT_MAXMEM, dklen=64)
    except (MemoryError, ValueError) as exc:
        raise CreatekeyError(f"scrypt を実行できませんでした (メモリ不足?): {exc}") from None
    finally:
        wipe(material)
    pool.absorb("scrypt", whitened)
    return time.perf_counter() - started


def _run_self_test(kats: List[Tuple[str, str]], jitter: JitterEntropySource,
                   drbg: TripleDrbg) -> int:
    out = sys.stdout
    with contextlib.suppress(AttributeError, ValueError):
        out.reconfigure(errors="backslashreplace")
    print(f"createkey {__version__} 自己診断", file=out)
    print("[既知解テスト]", file=out)
    for name, source in kats:
        print(f"  一致  {name}  -- {source}", file=out)
    print("[エントロピー源]", file=out)
    if jitter.healthy:
        print(f"  合格  CPU ジッタ: MCV 推定 {jitter.mcv_entropy:.2f} bit/サンプル "
              f"(想定 {jitter.ASSUMED_MIN_ENTROPY} 以上), RCT 閾値 {jitter.rct_cutoff}, "
              f"APT 閾値 {jitter.apt_cutoff}/{jitter.APT_WINDOW}, "
              f"{jitter.samples_accepted} サンプル異常なし", file=out)
    else:
        print(f"  注意  CPU ジッタ: 無効 ({jitter.failure})。OS の乱数だけで動作します", file=out)
    print(f"[統計検定] {STAT_P_MIN:g} <= p で合格 (カイ二乗は p <= {1 - STAT_P_MIN:g} も要求。"
          "偶然の不合格も 1 万回に数回は起こり得ます)", file=out)
    all_passed = True
    for name, p_value, two_sided in run_statistical_tests(drbg):
        passed = p_value >= STAT_P_MIN and (not two_sided or p_value <= 1 - STAT_P_MIN)
        all_passed &= passed
        print(f"  {'合格' if passed else '不合格'}  {name}: p = {p_value:.4f}", file=out)
    print("結論: すべて合格" if all_passed else "結論: 不合格あり", file=out)
    return 0 if all_passed else 1


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = build_parser().parse_args(argv)
    _harden_process()
    with contextlib.suppress(AttributeError, ValueError):
        sys.stderr.reconfigure(errors="backslashreplace")
    if args.paranoid:
        args.memory_hard = True
        if args.keyboard is None:
            args.keyboard = KEYBOARD_DEFAULT_KEYSTROKES
    say = (lambda message="": None) if args.quiet else _say

    drbg: Optional[TripleDrbg] = None
    sampler: Optional[UniformSampler] = None
    try:
        kats = run_power_on_self_tests()

        # 利用者の指定ミスは、キー連打などの重い処理より先に知らせる
        charset, emptied = build_charset(args.no_upper, args.no_lower, args.no_digits,
                                         args.no_symbols, args.symbols, args.exclude,
                                         args.exclude_ambiguous)
        require_each = not args.allow_missing_class
        target_bits = args.bits if args.bits is not None else (
            PARANOID_TARGET_BITS if args.paranoid else DEFAULT_TARGET_BITS)
        if args.length is not None:
            if args.length > MAX_LENGTH:
                raise CreatekeyError(f"長さは {MAX_LENGTH} 以下にしてください")
            length = args.length
        else:
            length = choose_length(charset.sizes, target_bits, require_each)

        pool = HedgePool()
        pool.absorb("context", context_bytes())
        jitter = JitterEntropySource()
        calibration = jitter.calibrate()
        if calibration is not None:
            pool.absorb("jitter", calibration)
        else:
            say(f"createkey: 注意: CPU ジッタ源を使いません ({jitter.failure})。"
                "OS の乱数だけで続行します (安全性には影響しません)")
        keyboard: Optional[KeyboardEntropySource] = None
        if args.keyboard:
            keyboard = KeyboardEntropySource()
            pool.absorb("keyboard", keyboard.collect(args.keyboard))
        scrypt_seconds = _whiten_with_scrypt(pool) if args.memory_hard else None
        drbg = TripleDrbg(pool, jitter if jitter.healthy else None)

        if args.self_test:
            return _run_self_test(kats, jitter, drbg)

        sampler = UniformSampler(drbg.random_bytes)
        generator = PasswordGenerator(charset, sampler, length, require_each)
        bits = entropy_bits(charset.sizes, length, require_each)
        alphabet_size = len(charset.alphabet)

        if emptied:
            say(f"createkey: 注意: 使える文字が残らなかった文字種を外しました: {', '.join(emptied)}")
        if bits < WEAK_WARNING_BITS:
            say(f"createkey: 注意: エントロピーが {bits:.1f} bit しかありません "
                f"({WEAK_WARNING_BITS} bit 以上を推奨。-l を外すか長くしてください)")
        if args.verbose:
            policy = ("各文字種を 1 文字以上含むもの全体から一様に選択" if require_each
                      else "全パターンから一様に選択")
            if jitter.healthy:
                jitter_line = (f"分解能 {jitter.granularity_ns} ns, MCV 推定 "
                               f"{jitter.mcv_entropy:.2f} bit/サンプル, RCT 閾値 {jitter.rct_cutoff}, "
                               f"APT 閾値 {jitter.apt_cutoff}/{jitter.APT_WINDOW} (誤警報率 2^-30)")
            else:
                jitter_line = f"無効 ({jitter.failure})"
            keyboard_line = (f"{keyboard.keystrokes} 打鍵 ({keyboard.events} イベント) を吸収"
                             if keyboard else "未使用 (-k で有効)")
            scrypt_line = (f"scrypt N=2^{SCRYPT_LOG2_N}, r={SCRYPT_R}, p={SCRYPT_P} で白色化 "
                           f"({scrypt_seconds:.2f} 秒)" if scrypt_seconds is not None
                           else "未使用 (-m で有効)")
            say(f"createkey {__version__} :: 無駄に暗号学的に強固なパスワード生成器")
            say(f"[1] 自己診断      既知解テスト {len(kats)} 件すべて一致"
                " (SHA-2 / SHA-3 / BLAKE2 / SHAKE / HMAC / scrypt / HMAC_DRBG)")
            say("[2] エントロピー源")
            say("      OS CSPRNG    os.urandom: リシード毎に 512 bit x 3 系統 (信頼の根)")
            say(f"      CPU ジッタ   {jitter_line}")
            say(f"      キーボード   {keyboard_line}")
            say(f"      メモリハード {scrypt_line}")
            say("[3] ヘッジプール  SHAKE256 と BLAKE2b の 2 系統に吸収 -> XOR で取り出し -> 毎回ラチェット")
            say("[4] DRBG          HMAC_DRBG (SP 800-90A) x 3 系統 "
                "[SHA-512 / SHA3-512 / BLAKE2b-512] の XOR 合成")
            say("                  パスワード毎に全系統を新鮮なエントロピーでリシード (予測耐性)")
            say("[5] 連続テスト    OS 出力と合成出力の重複検出、系統間の一致検出")
            say(f"[6] 文字選択      {alphabet_size} 種 ({charset.describe()}) から"
                "棄却サンプリング (剰余バイアスなし)")
            say(f"[7] 強度          長さ {length}: {policy}")
            say(f"                  エントロピー {bits:.2f} bit (目標 {target_bits:g} bit)")
            say(f"                  量子計算機 (Grover 探索) を考慮しても {bits / 2:.2f} bit 相当")
            say(f"                  毎秒 10^18 回の総当たりで{_describe_crack_time(bits)}")
        else:
            say(f"createkey: {length} 文字 / {alphabet_size} 種 / {bits:.1f} bit "
                f"(量子計算機を考慮しても {bits / 2:.1f} bit) / 自己診断・ヘルステスト合格")

        sys.stdout.flush()
        stdout = sys.stdout.buffer
        for _ in range(args.count):
            password = generator.generate()
            try:
                stdout.write(password)
                stdout.write(b"\n")
            finally:
                wipe(password)
        stdout.flush()

        if args.verbose:
            say(f"[統計] 生成 {generator.generated} 個 / リシード {drbg.reseeds} 回 "
                f"(DRBG 出力 {drbg.bytes_generated} バイト) / 棄却サンプリング "
                f"{sampler.rejections}/{sampler.draws} 回 / ポリシー棄却 {generator.policy_rejections} 回 / "
                f"連続テスト {drbg.os_monitor.checks + drbg.output_monitor.checks} 回すべて合格")
        return 0
    except CreatekeyError as exc:
        print(f"createkey: エラー: {exc}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        print("\ncreatekey: 中断しました", file=sys.stderr)
        return 130
    except BrokenPipeError:
        # 出力先が先に閉じた (例: | Select-Object -First 1)。後片付け時の再送を防ぐ
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, sys.stdout.fileno())
        return 1
    finally:
        if sampler is not None:
            sampler.discard()
        if drbg is not None:
            drbg.close()


if __name__ == "__main__":
    sys.exit(main())
