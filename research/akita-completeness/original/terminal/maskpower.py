from fractions import Fraction as F
from functools import cache
from math import log

from balancecurve import ceiling, single
from periodicrow import (
    C,
    J,
    P,
    alpha,
    cl,
    constants,
    fixed,
    grade,
    inflation,
    mass,
    peak,
    rp,
    settings,
    theta,
    velocity,
)
from tiltfield import root

assert __debug__
bins = 16


def diagonal(t, g, n, u):
    y = 2 - u
    R = F("1.6")
    m = F("1.55")
    z = F("2.65")
    assert F(".66") <= y <= F("1.34")
    assert t * m / (alpha * (1 - g)) <= F(".5")
    assert 128 * t * (F("3.45") + m) <= min(59, 81 * (1 - g * n / 12))

    def gain(U, R):
        return (
            31
            - 128 * peak
            + F(".66")
            + 4 * peak * (1 + F(".15") * (1 + F(".8") * U))
            + 64 * peak * (1 - peak) * R
        )

    w = t / alpha
    return t * (F("3.45") * gain(w, w * R) + gain(w * m / (1 - g), w * z / (1 - g)))


@cache
def diff(i, h, j, u):
    P.steps = P.steps[:i] + (j,) + P.steps[i + 1 :]
    d = min(7, i if i < 9 else i - 3)
    raw = C.raw(j, P.m.maxj[d], 1)[0]
    z = C.N.change(i, h, False) - C.N.change(i, h, True)
    p = F(35 if h else 100 - C.N.w[i], 100)

    def extra(p):
        y = min(u / 2, p)
        if y == p:
            return 0
        return C.N.missing(raw, j, d, y) - C.N.missing(raw, j, d, p)

    return max(extra(F(1, 2)), extra(p) + z) - max(z, 0)


@cache
def choice(t, g, n, T, m):
    a = root(T * (m + 1) / bins)
    b = root(T * (bins - m) / bins)
    R = F(".525") * t
    choices = tuple(
        F(v, 100)
        for v in (66, *range(67, 134, 3), 134)
        if R * a <= F(v, 100) * (ceiling - F(".000002"))
        and R * b <= F(200 - v, 100) * (ceiling - F(".000002"))
    )

    assert choices, (float(t), float(g), n, float(T), m)
    close = min(choices, key=lambda u: abs(u - 1))
    if n or t < F(".06"):
        return a, b, (close,)
    picked = {close}
    for level in (F(".8"), F(".9")):
        picked.add(
            min(
                choices,
                key=lambda u: (
                    abs(1 - u) + 5 * max(0, R * a / u - level, R * b / (2 - u) - level)
                ),
            )
        )
    return a, b, tuple(picked)


def public(i, h, r, j, j0, x, y):
    t0, _, _, _, _ = rp.public(r, h, i, j0, x, y)
    t, g, n, z, e = rp.public(r, h, i, j, x, y)
    assert 40 <= j <= j0 <= 100 and (not h or j == 60)
    assert 0 < t <= t0 <= F(".091")
    assert isinstance(z, F) and isinstance(e, F)
    delta, cost = fixed(t0)
    return t, t0, g, n, z, e - inflation(t) + t * mass * cost, delta


def prices(i, h, j, t, t0, g, n, tail, q, v, Y, k, b=0, d=0, Yq=0):
    assert not Yq or Yq > 1
    T = 540 + 185 * n * g / (1 - g) + 90 * tail

    def leg(x, u):
        return single(t, t0, n, g, k, b, d, tail, x, u, q, v, Y, Yq)

    def trial(a, w, u):
        m = diff(i, h, j, u)
        norm = F(".9") * t * v * (1 - max(F(0), u - 1) / 2)
        left = leg(a, u)
        right = leg(w, 2 - u)
        if left is None or right is None:
            return None
        base = (u * left + (2 - u) * right) / 2
        return m + alpha * (base - norm) + diagonal(t, g, n, u), u

    vals = []
    for index in range(bins):
        a, w, choices = choice(t, g, n, T, index)
        candidates = [score for u in choices if (score := trial(a, w, u)) is not None]
        assert candidates
        vals.append(min(candidates))
    assert all(isinstance(v, F) for v, _ in vals)
    return max(vals)[0]


def angular_test(i, t0, g, n, y, v, d):
    if i != 8:
        return
    _, sq, c, w = rp.limits(g, n, y > 26)
    s = F(".566") * t0
    f = rp.pp.root(F(sq, 2))
    assert s * f < 1
    ratio = rp.ratio(s, f, c, w) + F("1.9") * s
    assert (
        s * v * (ratio + s * rp.pp.root(w) * 1024 * rp.pp.root(d) / (6 * (1 - s * f)))
        < 1
    )


def central(i, h, r, j0, j, x, y, a, d):
    t, t0, g, n, z, e, delta = public(i, h, r, j, j0, x, y)
    v = rp.crange(x, y)
    Y = min(v for k, v in rp.caps if k <= x)
    k, b, w = tuple(
        map(max, zip(rp.shape(x if x else F(-7)), rp.shape(y), strict=True))
    )

    angular_test(i, t0, g, n, y, v, w)

    def term(p):
        q = rp.cap(r, p)
        mask = prices(i, h, j, t, t0, g, n, y > 26, q, v, Y, k, b, w)
        s, D = rp.trace[a]
        s0, D0 = rp.free[d]
        fee = t * delta / theta * (F("7.03") + (s0 - s) * p + D - D0)
        return (
            mask
            + fee
            - rp.tilt(t, a, d, p)
            - 2
            * t
            * mass
            * alpha
            * (
                rp.cap(r, p) - rp.profiles[r][3] * (y - x) ** 2 / 4
                if x
                else rp.cap(r, F(-7))
            )
        )

    w0 = term(x)
    w1 = term(y)
    assert max(e + w0, e + w1) < 250, (
        i,
        h,
        r,
        j0,
        j,
        x,
        y,
        float(e + w0),
        float(e + w1),
    )
    assert all(isinstance(v, F) for v in (w0, w1))
    return z * P.upper(e + max(w0, w1))


def plan(r, h, i, y, j, a, d):
    if i == 8:
        if not h:
            if r == 0:
                if y == F(19, 2):
                    a, d = 3, 2
                if y > F(19, 2) and y < 20:
                    j -= 5
            if r == 1:
                if y <= 4:
                    j -= 10
                if y == 7:
                    j -= 5
                if y == 10:
                    j -= 2
                if y == F(23, 2):
                    j -= 4
                if y == 13:
                    j -= 1
                if y == 15:
                    j -= 1
    elif not r and not h:
        if j >= 95:
            j = (83 if i == 1 else 85) if i != 7 else 90
        if y == 10:
            j = min(j, 85 if i in (6, 7) else 80)
    return j, a, d


@cache
def base(i, h, r, j0, j, tail):
    return public(i, h, r, j, j0, 20 if tail else 0, 26 if tail else 20)


def negative(i, h, r, j0, j, x, y, a, d):
    t, t0, g, n, z, e, delta = base(i, h, r, j0, j, x >= 20)

    def term(p, left):
        q = max(rp.cap(r, F(0)), rp.cap(r, -p))
        v = F(".03822") * (F("7.733") + p) ** 2
        w = prices(i, h, j, t, t0, g, n, 1, q, v, 55, F(".205"), Yq=rp.yclip(left))
        s, D = rp.trace[a]
        s0, D0 = rp.free[d]
        fee = t * delta / theta * (F("7.03") + (s0 - s) * p + D - D0)
        return w + fee - rp.tilt(t, a, d, p) - 2 * t * mass * alpha * F("9.9")

    vals = []
    width = 2 if n else 1
    for left in range(x, y, width):
        u = min(y, left + width)
        vals.extend([term(F(p), left) for p in (left, u)])
    assert e + max(vals) < 250, (i, h, r, j0, j, x, y, float(e + max(vals)))
    return 8 * z * P.upper(e + max(vals))


def aux(i, h, r, j0, j, x, y):
    t, t0, g, n, z, e, delta = base(i, h, r, j0, j, x >= 20)
    v = rp.crange(x, y)
    Y = min(v for low, v in rp.acaps if low <= x)
    Yq = (F("112") + F("26.47") - F("1.5") * rp.upper(x)) / F("1.96")
    k, b, d = tuple(map(max, zip(rp.shape(F(0)), rp.shape(y), strict=True)))

    angular_test(i, t0, g, n, y, v, d)

    def term(p):
        a = rp.upper(p)

        def eval0(q, v, Yq=0):
            return prices(i, h, j, t, t0, g, n, y > 26, q, v, Y, k, b, d, Yq)

        q = rp.cap(r, p)
        c = eval0(q, v)
        u = a / F("5.2")
        f = F(".03822") * (
            (F("7.733") + F("1.6") * u) ** 2 + F(".75") * (F(16, 15) * u) ** 2
        )
        c = max(c, eval0(rp.cap(r, 0), f, Yq))
        if y >= F(70, 9):
            u = a / F("3.2")
            f = F(".03822") * (
                (F("7.733") + F(".6") * u) ** 2 + F(".75") * (F(16, 15) * u) ** 2
            )
            c = max(c, eval0(rp.cap(r, u), f))
        trace = a - F("13.36")
        pure = F("1.5") * a - F("26.47")
        ratio = t * (1 + delta) / theta
        return (
            c
            - ratio * trace
            - (1 - ratio) * pure
            + t * delta / theta * F("7.03")
            - 2 * t * mass * alpha * rp.cap(r, 0)
        )

    excess = e + max(term(x), term(y))
    assert excess < 250, (i, h, r, j0, j, x, y, float(excess))
    return 8 * z * P.upper(excess)


def logv(v):
    return round(log(v.denominator) - log(v.numerator), 3)


def trial():
    steps = set()
    old_steps = set()
    with settings():
        C.Jbound = J
        P.rate = 34
        total = []
        for r in [0, 1, 2]:
            sums = []
            for i in [8, 7, 10, 1, 5, 9, 2, 3, 4, 6]:
                for h in [0, 1] if i <= 8 else [0]:
                    x = F(0)
                    for y, j, a, d in rp.central_steps(r, h, i):
                        assert x < y and (x or a == d == 0)
                        v, a, d = plan(r, h, i, y, j, a, d)
                        u = central(i, h, r, j, v, x, y, a, d)
                        print("c", r, i, h, x, y, v, logv(u), flush=True)
                        steps.add((r, h, i, v))
                        old_steps.add((r, h, i, j))
                        assert isinstance(u, F) and u > 0
                        sums.append(u)
                        x = y
                    assert x == (20 if h else rp.end)
                    x = 7
                    for y, j, a, d in rp.negative_steps(r, h, i):
                        v = min(j, 80) if i != 8 else j
                        u = negative(i, h, r, j, v, x, y, a, d)
                        print("n", r, i, h, x, y, v, logv(u), flush=True)
                        steps.add((r, h, i, v))
                        old_steps.add((r, h, i, j))
                        assert isinstance(u, F) and u > 0
                        sums.append(u)
                        x = y
                    assert x == (20 if h else 37)
                    x = rp.start
                    for y, j in rp.aux_steps(r, h, i):
                        y = min(y, rp.last)
                        v, a, d = plan(r, h, i, y, j, None, None)
                        u = aux(i, h, r, j, v, x, y)
                        print("a", r, i, h, x, y, v, logv(u), flush=True)
                        steps.add((r, h, i, v))
                        old_steps.add((r, h, i, j))
                        assert isinstance(u, F) and u > 0
                        sums.append(u)
                        x = y
                    assert x == (20 if h else rp.last)
            total.append(sum(sums))
            print("profile", r, logv(total[-1]), flush=True)
        assert len(old_steps) <= 256
        assert len(steps) <= 256, len(steps)
        return total


def review():
    constants()
    cl.variance()
    velocity.scalar()
    rp.parameters()
    rp.constants()
    assert F("1.027") * (240 * 2688 + (270000 + 192 * 42) * 2 / F(".66")) < 1550000
    assert F("1.027") * (240 * 3584 + (540000 + 192 * 56) * 2 / F(".66")) < 2650000
    assert alpha == F(".99")
    assert F(".9") < 4 * mass
    with settings():
        C.Jbound = J
        clips = rp.screens()
    return (
        P.m.outside()
        + clips
        + sum(
            F(1, 2**b)
            for b in (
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
                144,
                140,
            )
        )
    )


def check():
    out = review()
    state = P.steps, P.rate
    try:
        r, c, t = trial()
    finally:
        P.steps, P.rate = state
        grade.cache_clear()
    for value, goal, bits in ((r, F("90.88"), 130), (c, F("75.60"), 108)):
        total = (value + t) * P.upper(F(".001")) + out
        print(float(goal), float(total * P.upper(goal)), float(2 * total * 2**bits))
        assert isinstance(total, F)
        assert total * P.upper(goal) < 1
        assert 2 * total * 2**bits < 1


if __name__ == "__main__":
    check()
