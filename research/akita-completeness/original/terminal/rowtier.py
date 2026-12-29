from fractions import Fraction as F
from math import ceil, log

import rowschur as s
from signtier import upper

assert __debug__


def run():
    s.r10 = F("37.5")
    s.SCHEDULE = (0, 60, 66, 70, 74, 76, 74, 78, 102)
    s.setup.cache_clear()
    s.m.scalar.cache_clear()
    s.adjustment.cache_clear()
    total = s.m.outside() + 40 * upper(-108)
    for d in range(8, 0, -1):
        fixed, ref, t = s.setup(d)
        assert t <= F(".096")
        fee = t * F("10.24") / F(".096")
        l = F("24.1")
        if d == 8:
            v = s.main(t, l) + s.adjustment(s.SCHEDULE[d])
        else:
            z1, z2 = (s.rare(t, l, d, j) for j in (10, 11))
            v = max(z1, z2) + s.lg(1 + upper(-abs(z1 - z2)))
        goal = F((0, 11000, 11000, 10600, 10200, 9900, 9700, 9267, 9325)[d], 100)
        assert ref * upper(ceil(10**5 * 40 * (fixed + fee + v + goal)) / F(10**5)) < 1
        total += upper(-goal)
        print(d, float(t), float(goal), flush=True)
    print("total", -log(float(total)))
    assert total * upper(F("92.20")) < 1


if __name__ == "__main__":
    s.check()
    run()
