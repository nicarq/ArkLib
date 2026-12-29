from functools import cache

from perprice import part, prep, smooth
from tenherm import F, M, Q, ceil, comb, exp, herm, log, moment, upper


@cache
def coeff(n, m):
    if m >= 20:
        u = 237500 * n
        mom = moment(m, 10 - n)
        e = sum(comb(m, k) * mom[m - k] * u**k for k in range(m + 1))
        return M[m] + F(2375000**m, 2**189) + F(101, 100) * F(e, 2**125)
    p, g, c = prep(m)
    e = sum(
        abs(v) * F(n * 16000 * 224 + (10 - n) * 229152, 12000) ** i
        for i, v in enumerate(p)
    )
    return g + c / F(2**189) + F(101, 100) * e / F(2**125)


def f(n, x, m):
    k = coeff(n, m)
    if m >= 20:
        return k / (x - 1376667) ** m
    p, *_ = prep(m)
    r = F(x - 517 * 2240, 12000)
    return k / sum(v * r**i for i, v in enumerate(p))


def segment(n, a, b, m, tilt, step=2500):
    s = tilt / F(10**6)
    u = upper(s * (a - 1166000))
    g = upper(s * step)
    v = f(n, a, m) * u
    for x in range(a, b, step):
        v += f(n, x, m) * u * (g - 1)
        u = F(ceil(u * g * 10**20), 10**20)
    return v


def proof():
    from smoothfix import proof as check
    from tenmerge import s

    check()
    assert F(8, Q - 2) + F(1, 2**192) < F(101, 100 * 2**125)
    assert (F(6, Q * (2**32 - 99) ** 2) + F(1000, Q**2)) * F(Q, Q - 2) ** 6 + F(
        1, 2**192
    ) < F(1, 2**189)
    v, _ = herm(32, 10, 92, 1166000, 1350000, 0, depth=10, bits=124)
    assert v * upper(F(".094")) < exp(F(92, 10**6) * (1166000 - 517 * 2240), False)
    a = F(12, Q) * upper(F(92, 10**6) * (1770000 - 1166000 + 229712))
    lo = upper(-F(".094") * F(918, 920)) + a
    rare = 1 + a
    t = F("70.2")
    for x, y, m in ((1350000, 1560000, 14), (1560000, 1950000, 32)):
        lo += segment(3, x, y, m, 92)
        rare += segment(3, x, y, m, t)
    high = segment(3, 1950000, 2300000, 34, t)
    rare += high
    _, face = herm(32, 8, 92, 1166000, 1770000 - 2 * 344960, 0, depth=12, bits=110)
    extra = F(8, 2**137) * (
        part(1350000, 14, 124) + smooth(1560000, 32, 124) + smooth(1950000, 34, 124)
    ) + F(1, 2**155)
    absolute = F(12, Q) * face + f(3, 2300000, 34) + extra
    total = s.m.outside() + 40 * upper(-108) + absolute
    total += lo * upper(F("-95.4")) + high * upper(-81)
    total += rare * sum(
        upper(-F(x, 100)) for x in [11000, 11000, 10600, 10200, 9900, 9700, 9267]
    )
    print(
        "log prices",
        log(lo),
        log(rare),
        log(high),
        log(absolute),
        log(extra),
        log(total),
    )
    assert total * upper(F("92.3")) < 1


if __name__ == "__main__":
    proof()
