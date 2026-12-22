from collections import Counter
from itertools import product
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(os.environ["SRC"]) / "denseb"))
from masks import challenges
from bridge_checks import bridge, distribution
from hinges import lower_counts
from fractions import Fraction as F


def recurrence():
    for a, b in product(range(1, 11), range(8)):
        full = distribution(a, b)
        assert lower_counts(a, b) == full[: (a + 2 * b) // 2 + 1]
        assert full == full[::-1]
        assert all(x <= y for x, y in zip(full, full[1 : len(full) // 2 + 1]))
    for a, b in ((1, 0), (2, 1), (3, 2), (4, 3)):
        w = distribution(a, b)
        for M in (4, 8, 16):
            for k, bound in enumerate(bridge(a, b, M), 1):
                by_total = {}
                mass = 0
                for hs in product(range(len(w)), repeat=k + 1):
                    H = sum(hs)
                    row = by_total.setdefault(H, Counter())
                    weight = 1
                    for h in hs:
                        weight *= w[h]
                    for bits in product(range(2), repeat=k):
                        key = tuple(
                            (2 * sum(hs[: j + 1]) - H + bits[j]) % M for j in range(k)
                        )
                        row[key] += weight
                        mass += weight
                assert mass == 1 << ((k + 1) * (a + b) + k)
                assert F(sum(max(c.values()) for c in by_total.values()), mass) <= bound
    print("exact small sign-sum recurrence and bridge controls passed")


def packed(x):
    v = [0] * 128
    for i in range(16):
        v[i] = x[4 * i]
        v[64 + i] = x[64 + 4 * i]
        for r in (1, 2, 3):
            a, b = x[4 * i + r], x[64 + 4 * i + 4 - r]
            v[i + 16 * r] = a + b
            v[64 + i + 16 * (4 - r)] = b - a
    return v


def check(name, key):
    s2 = memoryview(Path(name + ".s2").read_bytes()).cast("b")
    s3 = memoryview(Path(name + ".bin").read_bytes()).cast("b")
    raw = memoryview(challenges(key)[-30 * 128 :]).cast("b")
    for j in (0, 1, 2, 170, 171, 172, 511, 512, 513, 767, 1022, 1023):
        z = [0] * 128
        for b in range(30):
            base = (b * 1024 + j) * 128
            for t in range(128):
                sign = raw[128 * b + t]
                if sign:
                    for i in range(128):
                        z[i] += (1 if i >= t else -1) * sign * s2[base + (i - t) % 128]
        assert min(z) >= -2184 and max(z) <= 1911
        for d in range(3):
            digit = [(x + 8) % 16 - 8 for x in z]
            start = 128 * (3 * j + d)
            assert packed(digit) == list(s3[start : start + 128])
            z = [(x - y) // 16 for x, y in zip(z, digit, strict=True)]
        assert not any(z)
    print(name, "twelve independent channel reconstructions passed")


if __name__ == "__main__":
    recurrence()
    for example, key in [("one", 0), ("other", 1), ("full", 3), ("empty", 4)]:
        check(example, key)
