from fractions import Fraction as F
from functools import cache
from math import ceil, log

import rowschur as s
from rowschur import lg, m, p, root, upper
from weightedgrid import charge

assert __debug__
s.tr = 89
s.sq = 350
s.f = F("3.9")
s.el = F(".11")
s.hp = F(".175")
lam = F("23")
rate = F("36.5")
threshold = 30
rows = {3: (14, 10, 8), 4: (12, 9, 7, 4)}
steps = (0, 60, 64, 68, 72, 74, 80, 84, 104, 70, 70)
gammas = (0, 72, 70, 66, 65, 62, 54, 48, 0, 54, 50)


@cache
def marked(t, n, g):
    eta = g / (1 - g)
    h, v, q, al = 10 * n, F(".75"), 37 * n, F(".15") * n
    x = 2 * F(".2625") * t
    r = 1 - x * s.f
    den = 1 - eta * min(
        x * s.f / r, x * v + x * x * q / (2 * r) if n == 1 else x * s.f / r
    )
    assert den > 0
    if n == 2:
        assert q / (2 * r) <= s.f * h
    b = 1 + x * s.el + (x * s.hp) ** 2 / r + eta * (root(al) + x * s.hp / r) ** 2 / den
    terms = (
        x * s.tr / 2
        + p.residual(t, s.f) * s.sq
        + eta * (x * h + x * x * q / r) / (2 * den)
    )
    old = p.rates
    oldY = p.Y
    assert all(c >= 0 for _, c in old)
    p.rates = [(z * b, c) for z, c in old]
    p.Y = 51
    try:
        return terms + p.leading(t, lam)
    finally:
        p.rates = old
        p.Y = oldY


@cache
def setup(i, b):
    d = i if i < 9 else i - 3
    step = steps[i]
    T = 240 + i
    m.schedule[T] = (step,) * 8
    fixed, r, ref = m.scalar(T, d, b)
    t = F(T, 1000) * r
    return fixed + m.grade(d, b) * (1 - r), ref, F(ceil(10**7 * t), 10**7)


@cache
def change(step, d):
    if d == 8:
        return charge(step, rate) - m.price(step, 1, 38)
    return charge(step, threshold) + 512 * (lg(F(m.low(step), m.Q)) - m.loglow(step, d))


@cache
def common(t):
    return s.main(t, lam)


def cost(i, b):
    fixed, ref, t = setup(i, b)
    assert t <= F(".096")
    fee = F(1090, 10**7) + t * 14 / F(".096")
    step = steps[i]
    w = F(4 * step, 3)
    if i == 8:
        v = common(t) + F(9, 10) * (
            F(8 - b, 8) * change(step, i) + F(3 * b, 32) * change(w, i)
        )
    else:
        d = i if i < 9 else i - 3
        mass = rate if d == 7 else m.grade(d, 1)
        g = F(gammas[i], 100)
        v = marked(t, 1 + (i >= 9), g) - g * (mass + (i >= 9) * threshold)
        if i in (6, 7):
            h = change(step, i)
            a = [
                F(9, 10)
                * (F(32 - 4 * (b - 1) - q, 32) * h + F(3 * (b - 1), 32) * change(w, i))
                for q in rows[b]
            ]
            v += max(a) + lg(
                sum(upper(F(ceil(10**7 * (y - max(a))), 10**7)) for y in a)
            )
        else:
            v += lg(F(b * (b - 1) if i >= 9 else b))
    z = -float(fixed + fee + v) - (log(ref.numerator) - log(ref.denominator)) / 40
    print(i, b, float(t), float(v), z, flush=True)
    goals = (0, 10800, 10500, 10100, 9850, 9566, 9740, 9285, 9321, 9790, 9354)
    goal = F(goals[i], 100)
    assert ref * upper(F(ceil(40 * 10**5 * (fixed + fee + v + goal)), 10**5)) < 1
    return upper(-goal)


if __name__ == "__main__":
    s.check()
    for b in [4, 3]:
        total = (
            m.outside()
            + 40 * upper(-108)
            + sum(cost(i, b) for i in [8, 7, 10, 6, 9, 5, 4, 3, 2, 1])
        )
        assert total * upper(F("92.02")) < 1
        print("total", b, -log(float(total)))
