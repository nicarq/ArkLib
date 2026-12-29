from rowtier import F, ceil, log, s, upper
from weightedgrid import charge


def mainprice(step):
    u = F(step)
    v = 4 * u / 3
    return F(".9") * (
        F(3, 4) * (charge(u, s.r10) - s.m.price(u, 1, 38))
        + F(3, 32) * (charge(v, s.r10) + charge(v, s.r11) - 2 * s.m.price(v, 1, 38))
    )


def one(d, step, lam, price, goal):
    s.SCHEDULE = tuple(step for i in range(9))
    s.setup.cache_clear()
    s.m.scalar.cache_clear()
    fixed, ref, t = s.setup(d)
    assert t <= F(".096") and step <= 102
    if d == 8:
        v = s.main(t, lam) + mainprice(step)
    else:
        z1, z2 = (s.rare(t, lam, d, j) for j in (10, 11))
        v = max(z1, z2) + s.lg(1 + upper(-abs(z1 - z2)))
    fee = t * price / F(".096")
    a = -float(fixed + fee + v) - (log(ref.numerator) - log(ref.denominator)) / 40
    print(d, step, float(t), float(lam), float(price), a, flush=True)
    assert ref * upper(F(ceil(40 * 10**5 * (fixed + fee + v + goal)), 10**5)) < 1
    return upper(-goal)


def merge():
    s.check()
    s.r10 = F("37.5")
    L = F("24.1")
    K = F("10.24")
    total = s.m.outside() + 40 * upper(-108) + upper(F("-95.3"))
    total += upper(F(".05")) * one(8, 102, L, K, F("95.4"))
    total += upper(F("-14.9")) * one(8, 78, L, K, F("81"))
    for d, step in enumerate((0, 60, 66, 70, 74, 76, 74, 78)):
        if d:
            goal = F((0, 11000, 11000, 10600, 10200, 9900, 9700, 9267)[d], 100)
            total += upper(F(".051")) * one(d, step, L, K, goal)
    print(-log(total))
    assert total * upper(F("92.4")) < 1


if __name__ == "__main__":
    merge()
