from fractions import Fraction as F
from math import ceil

from address_cost import both, missing
from groups import CELLS, TARIFF
from hinge import earlier
from live_labels import MISSING, complete, position
from paired_width import MAXIMUM, NATIVE, SHARED
from phase_cost import COMMON, removed
from rowbounds import Q
from window_prices import SCALE, SHARE


def whole():
    assert NATIVE == 4096
    count = 10 * Q**128 * 16**4096 + 20 * Q**64 * 256**2048
    assert F(count**2, Q**2048) < F(1, 2**24000)
    assert F(1, 2**257) + F(1, 2**24000) < F(1, 2**256)
    free = 20 * Q**64 * F(33**2, Q) ** 1024
    fixed = F(8**4096, Q**2048)
    joint = F(10 * Q**128 * 16**5120 + 20 * Q**64 * 256**3072, Q**1024)
    assert fixed + joint < F(1, 2**6100)
    print("response pair and later readouts, exponents", 24000, 6100)
    return 8 * F(1, 2**128) + 9 * free + 6 * (fixed + joint)


def openings():
    for a, b in ((78, 96), (96, 109)):
        aligned = [i for i in complete(a, b) if position(i)[1] % 8 == 0]
        assert all(i % 8 == 0 for i in aligned) and len(aligned) > MISSING
        print("opening rows and aligned count", a, b, len(aligned))
    low = F(10 * Q**128 * (16**7000 + 2**8192 * 16 ** (4800 + 255)), Q**1024)
    high = 2**8192 * both(2048, MAXIMUM)
    assert SHARED + 1024 < 4800 + 7000 and low < F(1, 2**60)
    assert high < F(1, 2**1000)
    short = 128 * 8**128 * removed(176, 16)
    assert short < F(1, 2**64)
    print("positive early rank loss exponents", 60, 1000)
    return low + high + short + missing() + 2 * COMMON


def last_six():
    assert SHARED == 10742
    for h in range(SHARED + 1):
        r = 2048 - (SHARED - h) // 4
        rank = 1024 if h <= 6650 else r
        assert 32 * rank >= 4096 + 4 * h + 2000
    native = 8**4096 * F(2**32, Q) ** 2048 * F(1, 4) ** 8192
    bits = 2 * 2 ** (31 + 3 * 2048) * F(2, Q) ** 256
    bound = F(2**32, Q) ** 2048 * F(1, 2**2000)
    total = F(1, 2**8190) + native + bits + 6 * bound
    assert earlier * total < F(1, 2**1759)
    print("high addresses, cutoff and loss exponent", 6650, 1759)
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert min(CELLS) >= 4 and max(map(max, TARIFF)) < 200000
    assert MISSING == 23
    charge = earlier * 1000 * (whole() + openings() + last_six()) / SHARE
    assert charge < F(4, SCALE)
    print("hinge charge in billionths", ceil(charge * SCALE))
