import sys
from fractions import Fraction as F
from math import ceil, log
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "terminal"))
from noM import P, allocation, change, targets
from seedprice import above

assert __debug__


def check():
    tail = above(-2 * F((687165 - 128 * 4816) ** 2, 128 * 416 * 64**2)) ** 45
    r = 1 - F(4760, 10000)
    frequency = r ** (-128) * above(F(3584, 10000 * r) - F(22500, 10000)) ** 128
    assert (tail + 64 * frequency**45) * 2**2500 < 1
    assert F(8, 2**50) + F(1, 2**32) + F(1, 2**39) + F(1, 2**1500) < F(1, 10**7)
    common = (
        P.m.outside() + 80 * P.upper(-108) + F(1, 2**171) + F(1, 2**136) + F(1, 2**140)
    )
    result = common
    for high in (True, False):
        for i in range(1, 9) if high else range(1, 11):
            price = P.price(i, high, F("8.70"), allocation)[0]
            charge = max(
                F(ceil(change(i, high, a) * 10**6), 10**6) for a in (False, True)
            )
            p = P.upper(F("-30.91") if high else F(targets[i], 1000)) * price
            result += p * P.upper(charge + F(1, 10**6))
    print("negative log", -log(float(result)))
    assert result * P.upper(F("90.15")) < 1 and result * 2**130 < 1


if __name__ == "__main__":
    check()
