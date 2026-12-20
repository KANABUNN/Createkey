"""createkey のテスト。実行: python -m unittest -v"""

import hashlib
import hmac
import io
import itertools
import os
import random
import string
import subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

import createkey as ck

SCRIPT = Path(__file__).with_name("createkey.py")
DEFAULT_SIZES = [26, 26, 10, 32]
FULL_ALPHABET = set((string.ascii_letters + string.digits + string.punctuation).encode())


def random_bytes(rng: random.Random, n: int) -> bytes:
    return bytes(rng.getrandbits(8) for _ in range(n))


def run_cli(*args, timeout=60):
    env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONDONTWRITEBYTECODE="1")
    proc = subprocess.run([sys.executable, str(SCRIPT), *args], stdin=subprocess.DEVNULL,
                          capture_output=True, timeout=timeout, env=env)
    return proc.returncode, proc.stdout, proc.stderr.decode("utf-8", "replace")


class FakeClock:
    """増分を外から与える単調増加の偽時計。"""

    def __init__(self, increments):
        self._increments = iter(increments)
        self.now = 0

    def __call__(self):
        self.now += next(self._increments)
        return self.now


def noisy_increments(seed=42, count=None):
    rng = random.Random(seed)
    source = itertools.count() if count is None else range(count)
    return (100 * rng.randrange(10, 40) for _ in source)


class ScriptedSource:
    """決め打ちのバイト列を返す乱数源 (UniformSampler のテスト用)。"""

    def __init__(self, data):
        self.data = bytearray(data)
        self.calls = 0

    def __call__(self, n):
        self.calls += 1
        if len(self.data) < n:
            raise AssertionError("スクリプトのバイト列が尽きました")
        chunk = bytearray(self.data[:n])
        del self.data[:n]
        return chunk


class ReferenceHmacDrbg:
    """SP 800-90A の擬似コードをそのまま写した、テスト専用の独立実装。"""

    def __init__(self, hash_name, entropy, nonce, personalization=b""):
        self.h = hash_name
        n = hashlib.new(hash_name).digest_size
        self.k, self.v = b"\x00" * n, b"\x01" * n
        self._update(entropy + nonce + personalization)

    def _update(self, data):
        self.k = hmac.digest(self.k, self.v + b"\x00" + data, self.h)
        self.v = hmac.digest(self.k, self.v, self.h)
        if data:
            self.k = hmac.digest(self.k, self.v + b"\x01" + data, self.h)
            self.v = hmac.digest(self.k, self.v, self.h)

    def reseed(self, entropy, additional=b""):
        self._update(entropy + additional)

    def generate(self, n, additional=b""):
        if additional:
            self._update(additional)
        out = b""
        while len(out) < n:
            self.v = hmac.digest(self.k, self.v, self.h)
            out += self.v
        self._update(additional)
        return out[:n]


class FixedDrbg:
    """常に同じブロックを返す偽 DRBG (TripleDrbg の検査用)。"""

    def __init__(self, byte):
        self.byte = byte

    def reseed(self, *args):
        pass

    def generate(self, n):
        return bytearray([self.byte]) * n

    def uninstantiate(self):
        pass


# -----------------------------------------------------------------------------


class KnownAnswerTests(unittest.TestCase):
    def test_all_power_on_self_tests_pass(self):
        self.assertEqual(len(ck.run_power_on_self_tests()), 14)

    def test_corrupted_hash_vector_stops_everything(self):
        name, source, compute, expected = ck._HASH_KATS[0]
        corrupted = format(int(expected, 16) ^ 1, "0128x")
        with mock.patch.object(ck, "_HASH_KATS", ((name, source, compute, corrupted),)):
            with self.assertRaises(ck.SelfTestError):
                ck.run_power_on_self_tests()

    def test_corrupted_drbg_vector_stops_everything(self):
        *head, out_hex = ck._DRBG_KATS[0]
        corrupted = out_hex[:-1] + ("0" if out_hex[-1] != "0" else "1")
        with mock.patch.object(ck, "_DRBG_KATS", (tuple(head) + (corrupted,),)):
            with self.assertRaises(ck.SelfTestError):
                ck.run_power_on_self_tests()

    def test_primitive_that_raises_is_a_self_test_failure(self):
        def broken():
            raise AttributeError("module 'hashlib' has no attribute 'scrypt'")

        with mock.patch.object(ck, "_HASH_KATS", (("scrypt", "RFC 7914", broken, "00"),)):
            with self.assertRaises(ck.SelfTestError):
                ck.run_power_on_self_tests()

    def test_reference_hmac_matches_rfc4231(self):
        self.assertEqual(ck.reference_hmac("sha512", b"Jefe", b"what do ya want for nothing?"),
                         hmac.new(b"Jefe", b"what do ya want for nothing?", "sha512").digest())


class HmacDrbgTests(unittest.TestCase):
    def test_matches_independent_reference_for_all_families(self):
        rng = random.Random(2026)
        for hash_name, _ in ck.DRBG_FAMILIES:
            with self.subTest(hash_name):
                entropy, nonce = random_bytes(rng, 64), random_bytes(rng, 32)
                pers = random_bytes(rng, 17)
                ours = ck.HmacDrbg(hash_name, entropy, nonce, pers)
                ref = ReferenceHmacDrbg(hash_name, entropy, nonce, pers)
                for step in range(12):
                    add = random_bytes(rng, rng.choice([0, 0, 5, 64]))
                    if step % 4 == 3:
                        fresh = random_bytes(rng, 64)
                        ours.reseed(fresh, add)
                        ref.reseed(fresh, add)
                    else:
                        n = rng.choice([1, 63, 64, 65, 300])
                        self.assertEqual(bytes(ours.generate(n, add)), ref.generate(n, add))

    def test_rejects_insufficient_entropy_and_nonce(self):
        with self.assertRaises(ValueError):
            ck.HmacDrbg("sha512", bytes(31), bytes(16))
        with self.assertRaises(ValueError):
            ck.HmacDrbg("sha512", bytes(32), bytes(15))
        drbg = ck.HmacDrbg("sha512", bytes(32), bytes(16))
        with self.assertRaises(ValueError):
            drbg.reseed(bytes(31))

    def test_request_size_limits(self):
        drbg = ck.HmacDrbg("sha512", bytes(32), bytes(16))
        for bad in (0, 65537):
            with self.assertRaises(ValueError):
                drbg.generate(bad)
        self.assertEqual(len(drbg.generate(65536)), 65536)

    def test_reseed_interval_is_enforced(self):
        drbg = ck.HmacDrbg("sha512", bytes(32), bytes(16))
        drbg.reseed_counter = ck.HmacDrbg.RESEED_INTERVAL + 1
        with self.assertRaises(ck.HealthTestError):
            drbg.generate(1)
        drbg.reseed(bytes(32))
        self.assertEqual(len(drbg.generate(1)), 1)

    def test_uninstantiate_wipes_state(self):
        drbg = ck.HmacDrbg("sha3_512", bytes(range(32)), bytes(16))
        drbg.uninstantiate()
        self.assertEqual(bytes(drbg._key), bytes(64))
        self.assertEqual(bytes(drbg._value), bytes(64))


class EntropySourceHealthTests(unittest.TestCase):
    def test_apt_cutoff_matches_sp800_90b_table_2(self):
        # SP 800-90B 表 2 (alpha = 2^-20, W = 512)
        for h, cutoff in {0.5: 410, 1: 311, 2: 177, 4: 62, 8: 13}.items():
            self.assertEqual(ck.apt_cutoff(512, h, 2.0 ** -20), cutoff, h)

    def test_rct_cutoff(self):
        self.assertEqual(ck.rct_cutoff(1, 2.0 ** -20), 21)
        self.assertEqual(ck.rct_cutoff(0.5, 2.0 ** -30), 61)

    def test_mcv_estimate(self):
        self.assertEqual(ck.mcv_min_entropy([7] * 100), 0.0)
        h = ck.mcv_min_entropy(list(range(256)) * 64)
        self.assertTrue(7.0 < h < 8.0, h)

    def test_calibration_accepts_noisy_timer(self):
        source = ck.JitterEntropySource(clock=FakeClock(noisy_increments()))
        data = source.calibrate()
        self.assertIsNotNone(data)
        self.assertTrue(source.healthy)
        self.assertEqual(source.granularity_ns, 100)
        self.assertEqual(len(data), 8 * source.CALIBRATION_SAMPLES)
        self.assertEqual(len(source.sample(256)), 8 * 256)

    def test_calibration_rejects_constant_timer(self):
        source = ck.JitterEntropySource(clock=FakeClock(itertools.repeat(1700)))
        self.assertIsNone(source.calibrate())
        self.assertFalse(source.healthy)
        self.assertIn("MCV", source.failure)
        self.assertIsNone(source.sample(16))

    def test_calibration_rejects_frozen_timer(self):
        source = ck.JitterEntropySource(clock=FakeClock(itertools.repeat(0)))
        self.assertIsNone(source.calibrate())
        self.assertIn("進みません", source.failure)

    def test_rct_trips_when_source_gets_stuck(self):
        increments = itertools.chain(noisy_increments(count=4097), itertools.repeat(1000))
        source = ck.JitterEntropySource(clock=FakeClock(increments))
        self.assertIsNotNone(source.calibrate())
        self.assertIsNone(source.sample(256))
        self.assertIn("RCT", source.failure)
        self.assertFalse(source.healthy)

    def test_apt_trips_when_one_value_dominates(self):
        biased = itertools.cycle([1000] * 9 + [1700])     # 連続は 9 回まで、だが 9 割が同じ値
        increments = itertools.chain(noisy_increments(count=4097), biased)
        source = ck.JitterEntropySource(clock=FakeClock(increments))
        self.assertIsNotNone(source.calibrate())
        self.assertIsNone(source.sample(2048))
        self.assertIn("APT", source.failure)


class PoolAndDrbgTests(unittest.TestCase):
    def test_pool_is_deterministic_and_ratchets(self):
        a, b = ck.HedgePool(), ck.HedgePool()
        for pool in (a, b):
            pool.absorb("x", b"data")
        first = a.extract(b"label")
        self.assertEqual(first, b.extract(b"label"))
        self.assertEqual(len(first), 64)
        self.assertNotEqual(a.extract(b"label"), first)

    def test_pool_domain_separation(self):
        a, b = ck.HedgePool(), ck.HedgePool()
        a.absorb("ab", b"c")
        b.absorb("a", b"bc")
        self.assertNotEqual(a.extract(b"l"), b.extract(b"l"))

    def test_repeat_monitor(self):
        monitor = ck.RepeatMonitor("テスト")
        monitor.check(b"a" * 64)
        monitor.check(b"b" * 64)
        with self.assertRaises(ck.HealthTestError):
            monitor.check(b"b" * 64)

    def test_stuck_os_rng_is_detected(self):
        drbg = ck.TripleDrbg(ck.HedgePool(), os_random=lambda n: b"\x42" * n)
        with self.assertRaises(ck.HealthTestError):
            drbg.random_bytes(32)

    def test_short_os_read_is_detected(self):
        with self.assertRaises(ck.HealthTestError):
            ck.TripleDrbg(ck.HedgePool(), os_random=lambda n: os.urandom(n - 1))

    def test_output_is_xor_of_three_streams(self):
        drbg = ck.TripleDrbg(ck.HedgePool())
        drbg._drbgs = [FixedDrbg(0x0F), FixedDrbg(0x33), FixedDrbg(0x55)]
        self.assertEqual(drbg.random_bytes(8), bytearray([0x0F ^ 0x33 ^ 0x55]) * 8)
        with self.assertRaises(ck.HealthTestError):    # 同じ合成出力の再出現
            drbg.random_bytes(8)

    def test_identical_streams_are_detected(self):
        drbg = ck.TripleDrbg(ck.HedgePool())
        drbg._drbgs = [FixedDrbg(1), FixedDrbg(1), FixedDrbg(2)]
        with self.assertRaises(ck.HealthTestError):
            drbg.random_bytes(8)

    def test_real_drbg_reseeds_on_every_request(self):
        jitter = ck.JitterEntropySource()
        jitter.calibrate()
        drbg = ck.TripleDrbg(ck.HedgePool(), jitter if jitter.healthy else None)
        outputs = {bytes(drbg.random_bytes(64)) for _ in range(20)}
        self.assertEqual(len(outputs), 20)
        self.assertEqual(drbg.reseeds, 20)
        drbg.close()


class SamplingTests(unittest.TestCase):
    def test_ct_lookup_matches_plain_indexing(self):
        for table in (bytes(range(33, 127)), bytes(range(256)), b"z"):
            for i in range(len(table)):
                self.assertEqual(ck.ct_lookup(table, i), table[i])

    def test_rejection_sampling_boundaries(self):
        # n = 94 は 7 bit マスク: 127 と 94 は棄却、5 は採用
        sampler = ck.UniformSampler(ScriptedSource(bytes([0x7F, 0xDE, 0x05]) + bytes(253)))
        self.assertEqual(sampler.below(94), 5)
        self.assertEqual((sampler.draws, sampler.rejections), (3, 2))
        self.assertEqual(bytes(sampler._buffer[:3]), bytes(3))     # 使った乱数は消去済み

    def test_multi_byte_range(self):
        sampler = ck.UniformSampler(ScriptedSource(bytes([0xFF, 0xFF, 0x01, 0x02]) + bytes(252)))
        self.assertEqual(sampler.below(1000), 0x0102)     # 0xFFFF & 0x3FF = 1023 は棄却

    def test_trivial_range_consumes_nothing(self):
        source = ScriptedSource(b"")
        self.assertEqual(ck.UniformSampler(source).below(1), 0)
        self.assertEqual(source.calls, 0)

    def test_discard_forces_fresh_randomness(self):
        source = ScriptedSource(bytes(512))
        sampler = ck.UniformSampler(source)
        sampler.below(10)
        sampler.discard()
        sampler.below(10)
        self.assertEqual(source.calls, 2)

    def test_sampler_is_uniform(self):
        sampler = ck.UniformSampler(lambda n: bytearray(os.urandom(n)), refill_bytes=4096)
        n, per = 94, 3000
        counts = [0] * n
        for _ in range(n * per):
            counts[sampler.below(n)] += 1
        statistic = sum((c - per) ** 2 for c in counts) / per
        self.assertGreater(ck.chi2_sf(statistic, n - 1), 1e-6)


class CharsetAndEntropyTests(unittest.TestCase):
    def test_default_charset(self):
        charset, emptied = ck.build_charset()
        self.assertEqual(charset.sizes, DEFAULT_SIZES)
        self.assertEqual(set(charset.alphabet), FULL_ALPHABET)
        self.assertEqual(emptied, [])

    def test_exclude_ambiguous(self):
        charset, _ = ck.build_charset(exclude_ambiguous=True)
        self.assertEqual(charset.sizes, [24, 25, 8, 28])
        self.assertFalse(set(ck.AMBIGUOUS.encode()) & set(charset.alphabet))

    def test_custom_symbols(self):
        charset, _ = ck.build_charset(symbols="!!@#")
        self.assertEqual(charset.classes[-1], ("記号", "!@#"))
        for bad in ("a", " ", "!あ"):
            with self.assertRaises(ck.CreatekeyError):
                ck.build_charset(symbols=bad)

    def test_emptied_class_is_reported(self):
        charset, emptied = ck.build_charset(exclude=string.digits)
        self.assertEqual(emptied, ["数字"])
        self.assertEqual(charset.sizes, [26, 26, 32])
        with self.assertRaises(ck.CreatekeyError):
            ck.build_charset(no_upper=True, no_lower=True, no_symbols=True, exclude=string.digits)

    def test_count_passwords_matches_brute_force(self):
        for sizes in ([2, 1], [1, 1, 1], [2, 2], [3, 1, 2]):
            labels = [i for i, size in enumerate(sizes) for _ in range(size)]
            for length in range(1, 6):
                brute = sum(1 for word in itertools.product(labels, repeat=length)
                            if set(word) == set(range(len(sizes))))
                self.assertEqual(ck.count_passwords(sizes, length, True), brute, (sizes, length))
                self.assertEqual(ck.count_passwords(sizes, length, False), sum(sizes) ** length)

    def test_choose_length_reaches_target_minimally(self):
        length = ck.choose_length(DEFAULT_SIZES, 256, True)
        self.assertEqual(length, 40)
        self.assertGreaterEqual(ck.entropy_bits(DEFAULT_SIZES, length, True), 256)
        self.assertLess(ck.entropy_bits(DEFAULT_SIZES, length - 1, True), 256)

    def test_single_character_alphabet_cannot_reach_target(self):
        with self.assertRaises(ck.CreatekeyError):
            ck.choose_length([1], 1, False)

    def test_acceptance_probability(self):
        p = ck.acceptance_probability(DEFAULT_SIZES, 4, True)
        self.assertAlmostEqual(p, 24 * 26 * 26 * 10 * 32 / 94 ** 4)
        self.assertEqual(ck.acceptance_probability(DEFAULT_SIZES, 4, False), 1.0)


class PasswordGeneratorTests(unittest.TestCase):
    def setUp(self):
        self.drbg = ck.TripleDrbg(ck.HedgePool())

    def tearDown(self):
        self.drbg.close()

    def test_every_class_present_even_when_short(self):
        charset, _ = ck.build_charset()
        generator = ck.PasswordGenerator(charset, ck.UniformSampler(self.drbg.random_bytes), 4)
        for _ in range(200):
            password = bytes(generator.generate())
            self.assertEqual(len(password), 4)
            self.assertEqual({charset.class_of[charset.alphabet.index(c)] for c in password},
                             {0, 1, 2, 3})
        self.assertGreater(generator.policy_rejections, 0)    # 4 文字だと 9 割以上が棄却される

    def test_uniform_over_compliant_set(self):
        charset = ck.Charset([("英字", "abc"), ("数字", "12")])
        generator = ck.PasswordGenerator(
            charset, ck.UniformSampler(self.drbg.random_bytes, refill_bytes=65536), 3)
        universe = ck.count_passwords(charset.sizes, 3, True)
        per = 200
        counts = {}
        for _ in range(universe * per):
            key = bytes(generator.generate(fresh=False))
            counts[key] = counts.get(key, 0) + 1
        self.assertEqual(len(counts), universe)
        statistic = sum((c - per) ** 2 for c in counts.values()) / per
        self.assertGreater(ck.chi2_sf(statistic, universe - 1), 1e-6)

    def test_too_short_for_policy_is_rejected(self):
        charset, _ = ck.build_charset()
        with self.assertRaises(ck.CreatekeyError):
            ck.PasswordGenerator(charset, ck.UniformSampler(self.drbg.random_bytes), 3)
        generator = ck.PasswordGenerator(charset, ck.UniformSampler(self.drbg.random_bytes), 1,
                                         require_each=False)
        self.assertEqual(len(generator.generate()), 1)


class KeyboardTests(unittest.TestCase):
    def test_collects_and_ignores_auto_repeat(self):
        keys = iter(["a", "a", "a", "b", "\x00H", "c"])
        stream = io.StringIO()
        source = ck.KeyboardEntropySource(read_key=lambda: next(keys),
                                          clock=FakeClock(itertools.count(1000, 37)), stream=stream)
        data = source.collect(4)
        self.assertEqual((source.keystrokes, source.events), (4, 6))
        self.assertEqual(len(data), 6 * 10 + 7)
        self.assertIn("4/4", stream.getvalue())

    def test_ctrl_c_aborts(self):
        keys = iter(["a", "\x03"])
        source = ck.KeyboardEntropySource(read_key=lambda: next(keys), stream=io.StringIO())
        with self.assertRaises(KeyboardInterrupt):
            source.collect(8)

    def test_requires_interactive_console(self):
        with mock.patch.object(sys, "stdin", io.StringIO()):
            with self.assertRaises(ck.CreatekeyError):
                ck.KeyboardEntropySource(stream=io.StringIO()).collect(4)


class StatisticsTests(unittest.TestCase):
    def test_chi2_survival_function(self):
        for statistic, dof, p in ((3.841458820694124, 1, 0.05), (23.209251158954356, 10, 0.01),
                                  (310.4573882199145, 255, 0.01), (0.0, 5, 1.0)):
            self.assertAlmostEqual(ck.chi2_sf(statistic, dof), p, places=9)


class CommandLineTests(unittest.TestCase):
    def assert_passwords(self, stdout, count, length):
        lines = stdout.split(b"\n")
        self.assertEqual(lines[-1], b"")
        self.assertEqual(len(lines) - 1, count)
        for line in lines[:-1]:
            self.assertEqual(len(line), length)
            self.assertTrue(set(line) <= FULL_ALPHABET, line)
        return lines[:-1]

    def test_default_run(self):
        code, out, err = run_cli()
        self.assertEqual(code, 0, err)
        (password,) = self.assert_passwords(out, 1, 40)
        for group in (string.ascii_uppercase, string.ascii_lowercase, string.digits, string.punctuation):
            self.assertTrue(set(password) & set(group.encode()))
        self.assertIn("262.2 bit", err)

    def test_quiet_count_and_length(self):
        code, out, err = run_cli("-q", "-n", "5", "-l", "20")
        self.assertEqual((code, err), (0, ""))
        self.assert_passwords(out, 5, 20)

    def test_bits_option(self):
        code, out, _ = run_cli("-q", "-b", "128")
        self.assertEqual(code, 0)
        self.assert_passwords(out, 1, ck.choose_length(DEFAULT_SIZES, 128, True))

    def test_charset_options(self):
        code, out, _ = run_cli("-q", "-n", "30", "-l", "24", "-x", "--no-symbols")
        self.assertEqual(code, 0)
        allowed = set((string.ascii_letters + string.digits).encode()) - set(ck.AMBIGUOUS.encode())
        for line in self.assert_passwords(out, 30, 24):
            self.assertTrue(set(line) <= allowed, line)

    def test_custom_symbols_and_exclude(self):
        code, out, _ = run_cli("-q", "-n", "30", "-l", "24", "-s", "!@#", "-e",
                               string.ascii_lowercase[:-1])
        self.assertEqual(code, 0)
        for line in self.assert_passwords(out, 30, 24):
            self.assertTrue(set(line) & set(b"!@#"))
            self.assertIn(b"z", line)
            self.assertFalse(set(line) & set(string.ascii_lowercase[:-1].encode()))
            self.assertFalse(set(line) & (set(string.punctuation.encode()) - set(b"!@#")))

    def test_verbose_report_and_stats(self):
        code, out, err = run_cli("-v", "-n", "2")
        self.assertEqual(code, 0)
        self.assert_passwords(out, 2, 40)
        for needle in ("[1] 自己診断", "HMAC_DRBG", "Grover", "[統計] 生成 2 個 / リシード "):
            self.assertIn(needle, err)

    def test_weak_length_warns(self):
        code, out, err = run_cli("-l", "8")
        self.assertEqual(code, 0)
        self.assert_passwords(out, 1, 8)
        self.assertIn("注意", err)

    def test_user_errors(self):
        for args, expected in ((("-l", "2"), 1), (("-s", "a"), 1), (("-l", "0"), 2),
                               (("-v", "-q"), 2), (("--no-upper", "--no-lower", "--no-digits",
                                                     "--no-symbols"), 1)):
            code, out, _ = run_cli(*args)
            self.assertEqual((code, out), (expected, b""), args)

    def test_keyboard_without_console_fails_cleanly(self):
        code, out, err = run_cli("--paranoid", "-q")
        self.assertEqual((code, out), (1, b""))
        self.assertIn("コンソール", err)

    def test_memory_hard(self):
        code, out, err = run_cli("-m", "-v")
        self.assertEqual(code, 0, err)
        self.assert_passwords(out, 1, 40)
        self.assertIn("scrypt N=2^18", err)

    def test_self_test(self):
        code, out, _ = run_cli("--self-test")
        self.assertEqual(code, 0)
        self.assertIn("結論: すべて合格", out.decode("utf-8"))

    def test_version(self):
        code, out, _ = run_cli("--version")
        self.assertEqual(code, 0)
        self.assertIn(ck.__version__, out.decode())


if __name__ == "__main__":
    unittest.main()
