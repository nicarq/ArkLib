import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "terminal"))
from complete import orders, ranks
from raw import budget, ordinary
from suffix import checkwindows, q

assert __debug__


def one(n, p, d, s):
    total = F()
    for r in range(1, 257):
        h = 8 * (n - p) * r - (d * r // 256 if r < 128 else d)
        bits = 4 * h - 64 * s * r
        assert bits >= 232
        total += F(4**s, 2 ** min(bits, 1000))
    return total


def test():
    orders()
    ranks()
    checkwindows()
    ordinary()
    budget()
    assert (2 * 66, 2 * 109) == (132, 218)
    assert F(2**32, q) ** (2048 * 110) < F(101, 100)
    assert 2 * one(86, 65, 511, 1) < F(1, 2**594)
    assert 2 * one(128, 110, 1022 + 4095, 4) < F(1, 2**222)
    for m in range(66):
        assert 2 * one(m + 63, m + 45, 5117, 4) < F(1, 2**222)
    assert all((t * 8 + j) * 256 < 1792 * 256 for t in range(4, 27) for j in range(8))
    for b in range(16, 29):
        X = range(1024 * b, 1024 * (b + 1))
        first = min((i - 15808) // 128 for i in X)
        last = max((i - 15808) // 128 for i in X)
        assert first == 4 + 8 * (b - 16) and last - first == 8 and last < 110
    print("opening <2^-594 on grid, joint outer <2^-222 on grid")


if __name__ == "__main__":
    test()
