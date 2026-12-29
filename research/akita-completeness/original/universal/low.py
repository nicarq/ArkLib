import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import P, exp_up

assert __debug__


def ex(t):
    return F(exp_up(t), P)


p = sum(
    comb(16, i)
    * sum((-1) ** j * comb(8 * i, j) * comb(128 - 8 * i, 31 - j) for j in range(32))
    ** 2
    for i in range(17)
)
assert p < 2 ** (196 + 16 - 13)

for d, j in [(4, 30), (5, 37), (6, 45)]:
    t = F(9 * j, 10**6)
    assert 288 / (1 - 128 * t / 3) + 5 <= 300 and (512 - 300) * 416 * t < 40
    for n in (64, 128):
        price = (
            1
            + ex(560 * t) ** n / 2 ** (13 * d)
            + ex(2392 * t) ** n / 2 ** (98 * d)
            + ex(9520 * t) ** n / 2 ** (129 * d)
        )
        assert price < F(10001, 10000)
    cost = 1024 * (4816 + 300 * 416 * t) + F(1, 10000) / F(j, 10**6)
    print(d, j, float(cost))
