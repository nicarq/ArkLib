import sys
from fractions import Fraction as F
from functools import cache, partial
from itertools import pairwise
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / s) for s in ("l3", "universal")
)
import singleopening as so
from rareprice import P, alpha, bc, constants, m, o, r, rp, shifted_delta, single

assert __debug__
central, negative, aux = m.central, m.negative, m.aux
stop = F(110)


@cache
def rate(profile, step):
    return o.public(8, 0, profile, 40, step, 0, 20)[1]


def comparison(x, plan):
    previous = x
    for y, j0, *_ in plan(0, 0, 8):
        for z, j1, *_ in plan(1, 0, 8):
            if z > previous:
                t0, t1 = rate(0, j0), rate(1, j1)
                assert 0 < t1 <= t0 <= F(".091")
                assert (1 - F(".275") * t1) / (1 - F(".275") * t0) <= 1 + r
            if z >= y:
                break
        assert z >= y
        previous = y


def apply(fn, Q, V, *args):
    old = bc.single, o.delta
    try:
        bc.single = partial(single, Q=Q, V=V)
        o.delta = shifted_delta
        return fn(*args)
    finally:
        bc.single, o.delta = old


def center(i, h, line, j0, j, x, y, *slopes):
    if line:
        return central(i, h, line, j0, j, x, y, *slopes)
    if x > 4:
        knots = [x, y]
    elif not x:
        assert y == 4 and j0 == 100
        knots = [0, 1, 3, 4, F("4.5")]
    else:
        assert x == 4 and y == F("9.5") and j0 == 100
        knots = [F("4.5"), F("6.5"), F("8.5"), y]
    old = m.prices
    m.prices = partial(old, width=knots[-1] - (knots[0] or -7))
    try:
        return max(
            apply(
                central, rp.cap(0, b), rp.crange(a, b), i, h, line, j0, j, a, b, *slopes
            )
            for a, b in pairwise(knots)
        )
    finally:
        m.prices = old


def auxiliary(i, h, line, j0, j, x, y):
    if line:
        return aux(i, h, line, j0, j, x, y)

    def value(w, b):
        u = rp.upper(y) / F(w)
        return F(".03822") * (
            (F("7.733") + F(b) * u) ** 2 + F(".75") * (F(16, 15) * u) ** 2
        )

    V = max(rp.crange(x, y), value("5.2", "1.6"), value("3.2", ".6"))
    assert rp.upper(y) <= F("3.2") * y
    return apply(aux, rp.cap(0, y), V, i, h, line, j0, j, x, y)


def signed(i, h, line, j0, j, x, y, a, d):
    if line:
        return negative(i, h, line, j0, j, x, y, a, d)
    t, t0, g, n, z, e, delta = m.base(i, h, line, j0, j, x >= 20)

    def q(p):
        return max(rp.cap(0, F(0)), rp.cap(0, -p))

    def v(p):
        return F(".03822") * (F("7.733") + p) ** 2

    def term(p, left, u):
        Yq = (stop + F("21.86") - F("3.3") * left) / F("1.96")
        assert Yq > 1

        def price():
            return m.prices(i, h, j, t, t0, g, n, 1, q(p), v(p), 55, F(".205"), Yq=Yq)

        w = apply(price, max(q(left), q(u)), v(u))
        s, D = rp.trace[a]
        s0, D0 = rp.free[d]
        fee = t * delta / m.theta * (F("7.03") + (s0 - s) * p + D - D0)
        return w + fee - rp.tilt(t, a, d, p) - 2 * t * m.mass * alpha * F("9.9")

    bins = 4 if x >= 20 else 2
    knots = (F(k, bins) for k in range(bins * x, bins * y + 1))
    price = max(term(p, left, u) for left, u in pairwise(knots) for p in (left, u))
    return 8 * z * P.upper(e + price)


def verify():
    constants()
    before = o.sharpen
    try:
        o.sharpen = so.merged
        with o.settings():
            P.rate = 35
            for x, plan in (
                (0, rp.central_steps),
                (7, rp.negative_steps),
                (rp.start, rp.aux_steps),
            ):
                comparison(x, plan)
    finally:
        o.sharpen = before
    p, z = bc.pp.rates[7]
    assert 2 * p * F("1.96") < 1
    extra = 8 * 40 * P.upper(
        z / 2 + 2 * bc.pp.lg(1 / (1 - 2 * p * F("1.96"))) - stop
    ) + F(1, 2**150)
    print("Extra", float(extra * 2**130))
    original = m.review
    try:
        m.review = lambda: original() + extra
        m.central, m.negative, m.aux = center, signed, auxiliary
        so.evaluate()
    finally:
        m.central, m.negative, m.aux = central, negative, aux
        m.review = original


if __name__ == "__main__":
    verify()
