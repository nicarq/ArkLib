from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99


def checks():
    L = 98

    def count(d):
        return max((comb(128 - d, t) << t) for t in range(min(128 - d, 31) + 1))

    s = sum(q ** (d + L - 127) * F(count(d), 2**129) ** 40 for d in range(128 - L, 128))
    assert F(1024, 1023) ** 2 * s < F(1, 2**345)
    f = sum(q ** (r - 1) * F(1, 2 ** (192 * r)) for r in range(1, 256))
    assert 18 * F(2**32, q) ** 2048 * f < F(1, 2**187)
    budget = 2**21 + 45 * 2048 + 2047 + 43 * 512 + 256
    assert F("1.01") * F(1024, 1023) / (1 - F(99, 2**32) * budget) < F("1.10")
    assert F("1.10") * sum(F(1, 2**j) for j in (182, 196, 187, 172)) < F(1, 2**168)
    for j in range(80):
        k = (171 * (j - 2)) % 512
        assert 0 <= k <= 25 or 170 <= k <= 196 or 341 <= k <= 367
        if 192 <= k < 224:
            assert k <= 196
            keep = {(k + 512 * b) // 32 for b in range(4, 7)}
            assert len(set(range(66, 109)) - keep) >= 40
        if 352 <= k < 416:
            assert k < 368


if __name__ == "__main__":
    checks()
