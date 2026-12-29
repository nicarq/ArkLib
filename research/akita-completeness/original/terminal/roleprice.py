from functools import cache
from math import ceil, log

from orbitfield import clip
from orbitplane import (
    C,
    F,
    J,
    P,
    angular,
    cap,
    caps,
    cut,
    end,
    free,
    grade,
    inflation,
    parameters,
    pp,
    profiles,
    schedule,
    screen,
    settings,
    shape,
    theta,
    top,
    trace,
)
from rolecap import faces, peak

assert __debug__


def limits(g, n, tail=0):
    u = n * g / (1 - g)
    return (
        145 + 20 * u,
        245 + 65 * u + 90 * tail,
        F(".60") + F(".45") * u + F(".75") * tail,
        F("5.5") + 3 * u + 3 * tail,
    )


def ratio(s, f, c, w):
    return 1 + s * c + s * s * w / (1 - s * f)


def price(t, q, g, n, Y, k, b, d, contrast, tail):
    tr, sq, c, w = limits(g, n, tail)
    f = pp.root(F(sq, 2))
    s = F(".525") * t
    assert s * f < 1
    loss = s * tr / 2 + (pp.lg(1 / (1 - s * f)) - s * f) * sq / (2 * f * f)
    kq = ratio(s, f, c, w)
    ku = kq + k * n * g / (1 - g)
    kq += F("1.9") * s
    simple = F(10**4)
    if s * contrast * kq < 1 and t * q * Y < 240:
        old = pp.rates, pp.Y
        try:
            pp.Y = Y
            pp.rates = [(a * ku, z * (1 - g * n / 12)) for a, z in old[0]]
            simple = loss + pp.leading(t, q) + 2 * pp.lg(1 / (1 - s * contrast * kq))
        finally:
            pp.rates, pp.Y = old
    s2 = F(".566") * t
    if not n and s2 * f < 1 and t * q * Y < 240:
        slope = ratio(s2, f, c, w) + F("1.9") * s2
        ratio0 = F(1, 6) * pp.root(d) * 1024
        if s2 * contrast * (slope + s2 * pp.root(w) / (1 - s2 * f) * ratio0) < 1:
            simple = min(
                simple,
                angular(t, q, Y, tr, sq, c, w, b, d)
                + 2 * pp.lg(1 / (1 - s2 * contrast * slope)),
            )
    assert simple < 10**4, (t, q, g, n, Y, k, b, d, contrast, tail)
    return simple - 3 * s * min(contrast, 15) / 2


price = cache(price)


def detached(t, q, g, n, Y, k, Yq, contrast, tail):
    tr, sq, c, w = limits(g, n, tail)
    f = pp.root(F(sq, 2))
    s = F(".525") * t
    assert s * f < 1
    loss = s * tr / 2 + (pp.lg(1 / (1 - s * f)) - s * f) * sq / (2 * f * f)
    kq = ratio(s, f, c, w)
    ku = kq + k * n * g / (1 - g)
    kq += F("1.9") * s
    u = max(0, t * q - 1 / (F(".525") * ku) + 1 / F(Y))
    assert u <= t * q
    base = loss + u * Y + pp.lg(1 / (1 - (t * q - u) * F(".525") * ku))
    trial = []
    for p, z in pp.rates:
        assert p >= F(".225") and p <= F(".2625")
        K = 1 / p - 1 / F(".2625") + 1 / (F(".2625") * kq)
        a = max(0, t * contrast - K / 2 + 2 / Yq)
        assert a <= t * contrast
        v = z / 2 + a * Yq
        r = 1 - 2 * (t * contrast - a) / K
        assert r > 0
        trial.append((float(v) - 2 * log(float(r)), v, r))
    _, v, r = min(trial)
    return base + v + 2 * pp.lg(1 / r) - 3 * s * min(contrast, 15) / 2


def negative_steps(r, h, i):
    if h:
        return [(20, 60, 2, 1)]
    if r == 2:
        return [(20, 45, 2, 1), (37, 40, 5, 3)]
    if r == 1:
        return [(17, 80 if i == 8 else 65, 2, 1), (20, 65, 5, 3), (37, 50, 5, 3)]
    if i == 8:
        return [(17, 100, 3, 1), (20, 75, 5, 3), (37, 60, 5, 3)]
    return [(16, 85, 2, 1), (20, 65, 5, 3), (37, 55, 5, 3)]


def public(r, h, i, j, x, y):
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
        opening = (
            F(".622") * j / 60 if j <= 60 else F(".622") + F(".726") * (j - 60) / 40
        )
        if y > 20:
            assert j <= 60 and x >= 20
            opening += F(".000001")
        fee += opening - F(C.N.targets[i], 1000)
    if r == 2:
        gain -= F(9 * j, 10**7) * (cut - 25033103)
    return t, g, n, val, fee + gain + inflation(t)


def tilt(t, a, d, z):
    slope, k = trace[a]
    p, u = free[d]
    return t / theta * (slope * z - k) + (1 - t / theta) * (p * z - u)


def yclip(x):
    return (F("111.8") + F("21.86") - F("3.3") * x) / F("1.96")


def negative(r, h, i, j, x, y, a, d):
    t, g, n, val, fee = public(r, h, i, j, x, y)

    def excess(z):
        q = max(cap(r, F(0)), cap(r, -z))
        contrast = F(".03822") * (F("7.733") + z) ** 2
        Yq = yclip(z - F(1, 4))
        return detached(t, q, g, n, 55, F(".205"), Yq, contrast, 1) - tilt(t, a, d, z)

    return (
        8 * val * P.upper(fee + max(excess(F(k, 4)) for k in range(x * 4, y * 4 + 1)))
    )


delta = F(7)
start = F(13, 2)
slope = F("2.3")
last = (85 - delta) / slope


def upper(x):
    return slope * x + delta


def central_steps(r, h, i):
    plan = [(F(a, 4), j, b, d) for a, j, b, d in schedule(r, h, i)]
    if h:
        return plan
    assert plan[-1][0] == end
    if plan[-2][0] < 22:
        plan[-1] = (F(22), plan[-1][1], 5, 3)
    else:
        plan.pop()
    return plan + [
        (F(26), 55 if not r else 40, 5, 3),
        (F(30), 50 if not r else 40, 5, 7),
        (end, 40, 5, 7),
    ]


@cache
def crange(x, y):
    D = []
    if x <= start:
        D.append(peak(faces(x, min(y, start), upper(start))))
    if y > start:
        D.append(peak(faces(max(x, start), y, delta, slope)))
    z = F(ceil(100 * max(D) * F(".03822") / F(".0404")), 100)
    if not x:
        z = max(z, F(".03822") * (F("7.733") + 7) ** 2)
    return F(ceil(10 * z), 10)


def central(r, h, i, j, x, y, a, d):
    t, g, n, val, fee = public(r, h, i, j, x, y)
    contrast = crange(x, y)
    Y = min(v for z, v in caps if z <= x)
    coeff = tuple(map(max, zip(shape(x if x else F(-7)), shape(y), strict=True)))

    def excess(z):
        return price(t, cap(r, z), g, n, Y, *coeff, contrast, y > 26) - tilt(t, a, d, z)

    return val * P.upper(fee + max(excess(x), excess(y)))


acaps = (
    (start, 47),
    (10, 42),
    (14, 36),
    (18, 30),
    (20, 26),
    (22, 23),
    (26, 17),
    (30, 10),
)


def aux_steps(r, h, i):
    a = central_steps(r, h, i)
    return [(y, j) for y, j, b, d in a if y > start]


def aux(r, h, i, j, x, y):
    t, g, n, val, fee = public(r, h, i, j, x, y)
    contrast = crange(x, y)
    Y = min(v for z, v in acaps if z <= x)
    Yq = (F("112") + F("26.47") - F("1.5") * upper(x)) / F("1.96")
    coeff = tuple(map(max, zip(shape(F(0)), shape(y), strict=True)))

    def excess(z):
        a = upper(z)
        q = cap(r, z)
        c = price(t, q, g, n, Y, *coeff, contrast, y > 26)
        u = a / F("5.2")
        e = F(".03822") * (
            (F("7.733") + F("1.6") * u) ** 2 + F(".75") * (F(16, 15) * u) ** 2
        )
        c = max(c, detached(t, cap(r, 0), g, n, Y, coeff[0], Yq, e, y > 26))
        if y >= F(70, 9):
            u = a / F("3.2")
            e = F(".03822") * (
                (F("7.733") + F(".6") * u) ** 2 + F(".75") * (F(16, 15) * u) ** 2
            )
            c = max(c, price(t, cap(r, u), g, n, Y, *coeff, e, y > 26))
        return (
            c
            - t / theta * (a - F("13.36"))
            - (1 - t / theta) * (F("1.5") * a - F("26.47"))
        )

    return 8 * val * P.upper(fee + max(excess(x), excess(y)))


def screens():
    charge = screen()
    p, z = pp.rates[6]
    assert p == F(".241") + F(2, 1230)
    v = F("1.96")
    assert 2 * p * v < 1
    a = z / 2 + 2 * pp.lg(1 / (1 - 2 * p * v))
    for k in [F("111.8"), F(112)]:
        charge += 8 * 40 * P.upper(a - k)
    assert shape(-F("13.59375"))[0] <= F(".205")
    assert F(1, 6) < F(".205") and 32**2 * F(".205") <= 4 * 64
    charge += 40 * P.upper(clip(55, F(".205") * F(3, 256)))
    charge += 40 * P.upper(clip(50, shape(-7)[1]))
    b = max(shape(0)[1], shape(end)[1])
    for x, Y in acaps:
        u = upper(x)
        contrast = max(F("1.3") * u - F("20.64"), F("1.5") * u - F("26.47"))
        assert clip(Y, b) - contrast < -103
        charge += 8 * 40 * P.upper(clip(Y, b) - contrast)
    charge += 8 * P.upper(F("30.86") - F("3.6") * 37)
    assert charge * 2**135 < 1
    return charge


def constants():
    from leafplane import D, images
    from rolecap import constants as ranges

    W = [
        (sum(1 for _, z in images if z == j // 8 * 8) - (not 208 <= j < 224))
        * (1 + (208 <= j < 224))
        for j in range(512)
    ]
    assert max(W) == 8
    s = 2 * top * F("21.25") * D / 10**6
    A = max(sum(1 / (1 - s * j) for j in W[k::3]) for k in range(3))
    assert F(".0404") * A * (1 - 8 * s) / 171 < F(".03822")
    assert ranges()[1] <= F("7.733")
    assert F(9, 4) * F(16, 15) ** 2 - 3 * F(16, 15) + 1 + F(3, 4) * F(16, 15) ** 2 <= F(
        "1.22"
    )
    assert F(".22") * 37 < 2 * ranges()[0]
    assert 37 * F("2.3") < 116
    assert upper(last) == 85 and upper(start) == F("21.95")


def calculation():
    totals = []
    tilts = set()
    for r in range(3):
        costs = [0, 0, 0]
        for h in [0, 1]:
            for i in range(1, 9 if h else 11):
                x = F(0)
                for y, j, a, d in central_steps(r, h, i):
                    assert x < y and (x or a == d == 0)
                    tilts.add((r, h, i, j))
                    costs[0] += central(r, h, i, j, x, y, a, d)
                    x = y
                assert x == (20 if h else end)
                x = 7
                for y, j, a, d in negative_steps(r, h, i):
                    assert x < y
                    tilts.add((r, h, i, j))
                    costs[1] += negative(r, h, i, j, x, y, a, d)
                    x = y
                assert x == (20 if h else 37)
                x = start
                for y, j in aux_steps(r, h, i):
                    y = min(last, y)
                    assert x < y
                    tilts.add((r, h, i, j))
                    costs[2] += aux(r, h, i, j, x, y)
                    x = y
                assert x == (20 if h else last)
                print(r, h, i, *[round(-log(float(x)), 4) for x in costs], flush=True)
        totals.append(sum(costs))
        print("total", r, -log(float(totals[-1])), flush=True)
    assert len(tilts) <= 256
    return totals


def check():
    parameters()
    constants()
    old = P.steps
    try:
        with settings():
            C.Jbound = J
            clipcost = screens()
            rare, common, tail = calculation()
            out = (
                P.m.outside()
                + clipcost
                + sum(
                    F(1, 2**j)
                    for j in (
                        171,
                        136,
                        140,
                        140,
                        145,
                        200,
                        147,
                        152,
                        160,
                        142,
                        142,
                        182,
                    )
                )
            )
            a = out + (rare + tail) * P.upper(F(".001"))
            b = out + (common + tail) * P.upper(F(".001"))
            print(-log(float(a)), -log(float(b)))
            assert a * P.upper(F("91.00")) < 1 and b * P.upper(F("76.05")) < 1
            assert 2 * a * 2**130 < 1 and 2 * b * 2**108 < 1
    finally:
        P.steps = old


if __name__ == "__main__":
    check()
