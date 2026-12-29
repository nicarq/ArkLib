from functools import cache
from math import log

from adaptplane import C, J, P, cut, grade, inflation, parameters, settings, theta, top
from orbitfield import F, angular, clip, pp

assert __debug__
profiles = tuple(
    tuple(map(F, row))
    for row in [
        (".454", "14.85", ".68", ".0235"),
        (".176", "20.2", ".925", ".032"),
        ("0", "24.2", "1.115", ".039"),
    ]
)
trace = tuple(
    (F(x), F(y) - F("7.03"))
    for x, y in [
        ("0", "7.03"),
        ("1.5", "11.95"),
        ("1.8", "13.79"),
        ("2", "15.20"),
        ("2.2", "17.47"),
        ("2.3", "19.29"),
    ]
)
free = tuple(
    tuple(map(F, row))
    for row in [
        ("0", "0"),
        ("2.8", "15.05"),
        ("3", "16.81"),
        ("3.2", "19.51"),
        ("3.3", "21.86"),
        ("3.4", "24.56"),
        ("3.5", "27.56"),
        ("3.6", "30.86"),
    ]
)
caps = ((0, 50), (10, 44), (14, 39), (18, 34), (22, 28), (26, 22), (30, 16))
end = F(145, 4)


def schedule(r, h, i):
    if h:
        return ((24, 60, 0, 0), (80, 60, 1 if not r else 4, 1 if not r else 2))
    if r == 2:
        return ((40, 80, 0, 0), (80, 45, 5, 3), (145, 40, 5, 7))
    if not r:
        if i == 8:
            return (
                (16, 100, 0, 0),
                (38, 100, 1, 0),
                (48, 90, 4, 2),
                (52, 85, 4, 2),
                (60, 80, 4, 3),
                (66, 75, 4, 3),
                (74, 70, 5, 3),
                (80, 65, 5, 3),
                (88, 60, 5, 3),
                (145, 55, 5, 3),
            )
        return (
            (22, 95, 0, 0),
            (40, 85, 3, 2),
            (56, 75, 4, 2),
            (80, 65, 5, 3),
            (145, 50, 5, 4),
        )
    if i == 8:
        return (
            (16, 95, 0, 0),
            (28, 85, 2, 1),
            (40, 75, 3, 2),
            (46, 70, 4, 2),
            (52, 65, 4, 2),
            (60, 60, 4, 2),
            (70, 55, 4, 3),
            (80, 50, 4, 3),
            (88, 45, 5, 3),
            (145, 40, 5, 3),
        )
    return (
        (22, 75, 0, 0),
        (40, 65, 3, 2),
        (60, 55, 3, 2),
        (80, 45, 4, 3),
        (145, 40, 5, 7),
    )


def shape(x):
    a = (F(".625") + x / F("21.75")) ** 2
    z = F("1.05") ** 2
    q = F(".53") ** 2
    D = 6 * a + z + 4 + q
    return (
        z / D,
        F(3, 256) * (6 * a * a + z * z + 4 + q * q) / D**2,
        F(40, 8**6) * (6 * a**3 + z**3 + 4 + q**3) / D**3,
    )


def geometry(lo, hi):
    return tuple(map(max, zip(shape(lo), shape(hi), strict=True)))


def screen():
    assert max(shape(0)[0], F(1, 6)) <= F(".17")
    assert 32**2 * F(".17") / 64 <= 4
    out = 0
    for (l0, y), u0 in zip(caps, [b for b, _ in caps[1:]] + [end], strict=True):
        b = geometry(l0, u0)[1]
        price = clip(y, b) - max(p * l0 - v for p, v in free)
        print("screen", l0, y, float(price))
        assert price < -102
        out += 40 * P.upper(price)
    return out


def cap(r, x):
    _, a, b, c = profiles[r]
    return a + b * x + c * x * x


def limits(g, n):
    u = n * g / (1 - g)
    return 145 + 20 * u, 245 + 65 * u, F(".60") + F(".45") * u, F("5.5") + 3 * u


@cache
def charge(t, q, g, n, Y, k, b, d):
    tr, sq, c, w = limits(g, n)
    f = pp.root(F(sq, 2))
    s = F(".525") * t
    assert s * f < 1
    loss = s * tr / 2 + (pp.lg(1 / (1 - s * f)) - s * f) * sq / (2 * f * f)
    slope = 1 + k * n * g / (1 - g) + s * c + s * s * w / (1 - s * f)
    old = pp.rates, pp.Y
    try:
        pp.Y = Y
        pp.rates = [(a * slope, z * (1 - g * n / 12)) for a, z in old[0]]
        simple = loss + pp.leading(t, q)
    finally:
        pp.rates, pp.Y = old
    if n:
        return simple
    return min(simple, angular(t, q, Y, tr, sq, c, w, b, d))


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
        if y > 20:
            assert j <= 60 and x >= 20
            step += F(".000001")
        fee += step - F(C.N.targets[i], 1000)
    if r == 2:
        gain -= F(9 * j, 10**7) * (cut - 25033103)
    Y = min(v for z, v in caps if z <= x)
    coeff = geometry(x, y)

    def excess(z):
        slope, k = trace[a]
        p, u = free[d]
        return (
            charge(t, cap(r, z), g, n, Y, *coeff)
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
                for last, j, a, d in schedule(r, h, i):
                    cases += 1
                    y = F(last, 4)
                    assert x < y and (x or a == d == 0)
                    b += debit(r, h, i, j, x, y, a, d)
                    x = y
                assert x == (20 if h else end)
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
            clipcost = screen()
            rare, common, tail = calculate()
            out = (
                P.m.outside()
                + clipcost
                + sum(
                    F(1, 2**j)
                    for j in (171, 136, 140, 140, 145, 200, 147, 152, 160, 142, 182)
                )
            )
            a = out + (rare + tail) * P.upper(F(".001"))
            b = out + (common + tail) * P.upper(F(".001"))
            print(-log(float(a)), -log(float(b)))
            assert a * P.upper(F("91.87")) < 1 and b * P.upper(F("76.55")) < 1
            assert 2 * a * 2**130 < 1 and 2 * b * 2**108 < 1
    finally:
        P.steps = old


if __name__ == "__main__":
    check()
