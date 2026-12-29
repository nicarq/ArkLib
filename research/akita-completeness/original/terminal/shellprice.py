import sys
from contextlib import contextmanager
from math import log

import coherent as C
from coherent import F, P, pp
from leafplane import inflation
from outerplane import grade

assert __debug__
mu = F(".438")
cut = 25400000
J = 582
bound = 629
plane = 14


@contextmanager
def settings():
    old = C.mu, C.d, C.Jbound, P.m.raw, P.common, P.marked
    C.raw.cache_clear()
    P.price.cache_clear()
    grade.cache_clear()
    try:
        C.mu = mu
        C.d = mu / 64
        C.Jbound = J
        P.m.raw = C.raw
        P.common = lambda *args: F(0)
        P.marked = lambda *args: F(0)
        yield
    finally:
        C.mu, C.d, C.Jbound, P.m.raw, P.common, P.marked = old
        C.raw.cache_clear()
        P.price.cache_clear()
        grade.cache_clear()


def parameters():
    d = mu / 64
    assert 528 + mu * 122 <= J and (bound - 528) ** 2 >= mu**2 * 122**2 * F(224, 64)
    assert 32**2 * ((cut - 25033103) / d + F(cut, 4)) <= 64 * 114688 * 92**2
    assert 16 + 14 + 92 == 122
    proxy = F(85, 4) * 3844
    assert 2 * 40 * 100 * P.upper(-F(".99") * 14**2 * 114688 / (2 * proxy)) * 2**160 < 1
    radius = F(".292")
    tau = P.theta / 10**6
    gap = radius - 2 * tau * 124 * 5952 * (1 + mu * F("1.48"))
    assert gap > 0 and 2048 * P.upper(-(gap**2) / (4 * tau * 248)) < F(1, 10**12)
    collision = (
        sum(P.upper(2 * radius * i) for i in range(16))
        / sum(1 / P.upper(-radius * i) for i in range(16)) ** 2
    )
    assert (
        collision < F(".385") ** 2
        and 36 * 2 ** (455 + 64 + 180) * F(".385") ** (8 * 64) < 1
    )
    assert bound <= C.bound and C.Jbound >= J
    y = F(2 * 90, 10**5 * 1024)
    norm = F(31, 2) * J * 224
    r = 224 * (5952 + bound - 528) * 96
    assert 1 + y * r + F(C.bigexp(y * norm), C.Q) * (r / norm) ** 2 < 2**20


def budget(i, h):
    if i == 8:
        return F("3.3") if h else F("10.7")
    return (C.higher if h else C.ordinary)[i] - F("1.8")


def verify(files):
    parameters()
    with settings():
        outside = (
            P.m.outside()
            + 40 * P.upper(-108)
            + sum(F(1, 2**j) for j in (171, 136, 140, 140, 145, 200, 147, 152, 160))
        )
        rare = moderate = F(0)
        for h, budgets in enumerate([C.ordinary, C.higher]):
            for i in range(1, len(budgets)):
                b = budget(i, h)
                assert inflation(grade(i, h)[0]) < F("1.2")
                price, fee, gain = C.public_cost(i, h)
                x = price * P.upper(fee + gain + b)
                y = price * P.upper(fee + b + 15)
                print(
                    h,
                    i,
                    b,
                    round(-log(float(x)), 4),
                    round(-log(float(y)), 4),
                    flush=True,
                )
                rare += x
                moderate += y
        rare += moderate * P.upper(-F(54, 10**6) * (cut - 25033103))
        rare = outside + rare * P.upper(F(".001"))
        moderate = outside + moderate * P.upper(F(".001"))
        print(-log(float(rare)), -log(float(moderate)))

        assert rare * P.upper(F("90.90")) < 1 and moderate * P.upper(F("77.84")) < 1
        assert 2 * rare * 2**130 < 1 and 2 * moderate * 2**108 < 1
        if files:
            import outercheck

            original = outercheck.calculate
            try:
                outercheck.calculate = calculate
                outercheck.check(files, inflation)
            finally:
                outercheck.calculate = original


def calculate(rare, hi, i, z):
    t, g, n = grade(i, hi)
    q0 = plane if rare else 23
    assert z[:2] == z[2:]
    old = pp.rates, pp.Y
    try:
        pp.Y = 51
        pp.rates = [(a * F(z[1], 1000), b * (1 - n * g / 12)) for a, b in old[0]]
        value = F(z[0], 1000) + pp.leading(t, q0)
    finally:
        pp.rates, pp.Y = old
    return value, budget(i, hi) + 15 * (1 - rare)


if __name__ == "__main__":
    verify(sys.argv[1:])
