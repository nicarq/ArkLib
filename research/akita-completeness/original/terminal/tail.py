import sys
from fractions import Fraction as F
from pathlib import Path

from law import exp, p

sys.path.append(str(Path(__file__).resolve().parents[1] / "precursor"))
from seedprices import SCALE, log_pair

assert __debug__
tilts = (32, 40, 50, 60, 70, 80, 90, 100, 103)
windows = ((4, 5, 6, 11, 12), (18, 19, 20, 25, 26), (39, 40, 41, 46, 47))
ln2 = F(693, 1000)
rho = F(2**32, p)
cap = 1457283367
H = 36624205


def low(t):
    return 224 * t * (342 + 2 * t * 1024**2 / 8)


def verify():
    assert exp(ln2, True) < 2
    for i, rows in enumerate(windows, 4):
        assert len(set(rows)) == 5
        assert all(
            n % 7 >= 4 and (560 + 6 * n) // 128 == (565 + 6 * n) // 128 == i
            for n in rows
        )
    assert rho**640 < 2
    assert rho ** (128 * 104) * (1 + F(1, 4 * 64**3)) ** 128 < 2
    assert 4096 * len(tilts) * 12 * 2**180 < 2**200
    for st in tilts:
        s = F(st, SCALE)
        t = s * (1 + F(17, 4096))
        assert exp(8 * s, True) < 1 + 10 * s
        base = sum(log_pair(j, F(st)) for j in range(5)) / SCALE
        price = base + 5 * low(s) + 224 * 5 * 24 * 5 * s
        cost = 9 * price + 30 * 224 * 1024 * t
        carry = 2 * F(17, 16) * cap / 4096
        other = (
            7 * 224 * 5124 * s
            + 128 * low(t)
            + 48 * (5 * low(s) + 224 * 4 * s)
            + (carry - H) * s
        )
        print(st, float(cost / ln2), float(other / ln2))
        assert cost < (10239 - 100) * ln2
        assert cost + other < 9900 * ln2
    assert F(4096 * len(tilts) * 7 * 2, 2 ** (10239 - 100 - 9900)) < F(1, 2**200)
    assert (
        F(101, 100) * F(27, 10) * F(4096, 100) + exp(F(96), True) / 2**142
        < 5 * exp(F(96), False) / 2**134
    )


if __name__ == "__main__":
    verify()
