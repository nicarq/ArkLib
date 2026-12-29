from functools import cache
from math import log

from coherent import F, P, pp
from leafplane import inflation
from outerplane import grade
from shellprice import C, settings

assert __debug__

profiles = tuple(
    tuple(map(F, row))
    for row in (
        (".454", "14.6", ".62", ".007"),
        (".176", "19.7", ".86", ".009"),
        ("0", "24", "1.12", ".014"),
    )
)
cut = 26500000
J = 625
bound = 710
theta = F(".096")
top = F(".091")
trace = tuple(
    tuple(map(F, x))
    for x in (("0", "0"), ("1.5", "6.37"), ("1.8", "8.33"), ("2", "11.82"))
)
free = tuple(
    tuple(map(F, x))
    for x in (("0", "0"), ("3", "18.11"), ("3.2", "22.74"), ("3.3", "26.16"))
)


def schedule(r, h, i):
    if h:
        return (
            ((28, 60, 0, 0), (152, 60, 2, 1))
            if not r
            else ((23, 60, 0, 0), (152, 60, 3, 3))
        )
    if r == 2:
        return ((28, 40, 0, 0), (152, 40, 2, 1))
    if r == 0:
        if i == 8:
            return (
                (20, 100, 0, 0),
                (39, 100, 1, 0),
                (51, 95, 2, 1),
                (65, 85, 2, 1),
                (77, 80, 2, 1),
                (91, 70, 3, 1),
                (152, 60, 3, 3),
            )
        if i in (6, 7):
            return ((24, 95, 0, 0), (65, 85, 2, 1), (152, 60, 2, 1))
        return ((36, 80, 0, 0), (152, 65, 3, 1))
    if i == 8:
        return (
            (23, 85, 0, 0),
            (34, 80, 1, 1),
            (42, 75, 2, 1),
            (52, 70, 2, 1),
            (62, 65, 2, 1),
            (75, 60, 2, 1),
            (152, 50, 3, 2),
        )
    if i in (6, 7):
        return ((23, 75, 0, 0), (42, 70, 2, 1), (67, 60, 2, 1), (152, 45, 2, 1))
    return ((33, 60, 0, 0), (152, 50, 3, 1))


def parameters():
    m = profiles[0][0]
    for mu, n in [(m, 209), (profiles[1][0], 305)]:
        assert (
            16 * 64 * ((cut - 25033103) / (mu / 64) + F(cut, 4))
            <= 64 * 114688 * (n - 30) ** 2
        )
        assert 528 + mu * n <= J and (bound - 528) ** 2 >= mu**2 * n**2 * F(224, 64)
    radius = F(".292")
    tau = top / 10**6
    gap = radius - 2 * tau * 124 * 5952 * (1 + m * F("1.48"))
    assert gap > 0 and 2048 * P.upper(-(gap**2) / (4 * tau * 248)) < F(1, 10**12)
    assert bound <= C.bound and C.Jbound > J
    y = F(2 * 90, 10**5 * 1024)
    norm = F(31, 2) * J * 224
    z = 224 * (5952 + bound - 528) * 96
    assert 1 + y * z + F(C.bigexp(y * norm), C.Q) * (z / norm) ** 2 < 2**20


def cap(r, x):
    _, a, b, c = profiles[r]
    return a + b * x + c * x * x


@cache
def limits(g, n):
    u = n * g / (1 - g)
    a = 165 + 20 * u
    b = 280 + 65 * u
    c = F(".97") + F(".45") * u
    d = 5 + 3 * u
    return a, b, c, d


@cache
def proxy(t, g, n):
    u = n * g / (1 - g)
    a, b, c, d = limits(g, n)
    f = pp.root(b / 2)
    s = F(".525") * t
    assert s * f < 1
    loss = s * a / 2 + (pp.lg(1 / (1 - s * f)) - s * f) * b / (2 * f * f)
    slope = 1 + F(".15") * u + s * c + s * s * d / (1 - s * f)
    return loss, slope


@cache
def cost(r, x, t, g, n):
    H, b = proxy(t, g, n)
    old = pp.rates, pp.Y
    try:
        pp.Y = 51
        pp.rates = [(a * b, z * (1 - g * n / 12)) for a, z in old[0]]
        return H + pp.leading(t, cap(r, x))
    finally:
        pp.rates, pp.Y = old


def debit(r, h, i, j, x, y, a, d):
    m = profiles[r][0]
    C.mu = m
    C.d = m / 64
    P.steps = P.steps[:i] + (j,) + P.steps[i + 1 :]
    P.price.cache_clear()
    grade.cache_clear()
    t, g, n = grade(i, h)
    assert t <= top and 40 <= j <= 100 and (not h or j == 60)
    val, fee, gain = C.public_cost(i, h)
    if not h:
        step = F(".622") * j / 60 if j <= 60 else F(".622") + F(".726") * (j - 60) / 40
        fee += step - F(C.N.targets[i], 1000)
    if r == 2:
        gain -= F(9 * j, 10**7) * (cut - 25033103)

    def excess(z):
        slope, k = trace[a]
        p, u = free[d]
        return (
            cost(r, z, t, g, n)
            - t / theta * (slope * z - k)
            - (1 - t / theta) * (p * z - u)
        )

    return val * P.upper(fee + gain + inflation(t) + max(excess(x), excess(y)))


def calculate():
    totals = []
    cases = 0
    for r in range(3):
        total = 0
        for h in (0, 1):
            for i in range(1, 9 if h else 11):
                b = 0
                x = 0
                for end, j, a, d in schedule(r, h, i):
                    cases += 1
                    y = F(end, 4)
                    assert x < y and (x or a == d == 0)
                    b += debit(r, h, i, j, x, y, a, d)
                    x = y
                assert x == 38
                print(r, h, i, round(-log(float(b)), 4), flush=True)
                total += b
        print("profile", r, -log(float(total)), flush=True)
        totals.append(total)
    assert cases <= 256
    return totals


def check():
    parameters()
    old = P.steps
    try:
        with settings():
            C.Jbound = J
            rare, common, tail = calculate()
            out = (
                P.m.outside()
                + 40 * P.upper(-108)
                + sum(
                    F(1, 2**j)
                    for j in (171, 136, 140, 140, 145, 200, 147, 152, 160, 142, 182)
                )
            )
            a = out + (rare + tail) * P.upper(F(".001"))
            b = out + (common + tail) * P.upper(F(".001"))
            print(-log(float(a)), -log(float(b)))
            assert a * P.upper(F("91.56")) < 1 and b * P.upper(F("76.57")) < 1
            assert 2 * a * 2**130 < 1 and 2 * b * 2**108 < 1
    finally:
        P.steps = old


if __name__ == "__main__":
    check()
