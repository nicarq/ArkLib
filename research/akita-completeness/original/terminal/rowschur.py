from fractions import Fraction as F
from functools import cache
from math import ceil, factorial, log

import fewangle as a
import onerow as m
import plainprice as p
from projection import lg
from signtier import root, upper

assert __debug__
f = F("3.9")
tr = 86
sq = 348
el = F(".107")
hp = F(".16")
r10 = F("37")
r11 = F("31")
SCHEDULE = (0, 60, 66, 70, 74, 76, 76, 80, 104)
G = (0, 75, 72, 68, 66, 64, 62, 57, 0)


def rare(t, l, d, j):
    gamma = F(76 if j == 11 and d == 7 else G[d], 100)
    eta = gamma / (1 - gamma)
    h, v, q, al = (
        (F("2.7"), F(".41"), F("6.7"), F(".141"))
        if j == 10
        else (F("2.5"), F(".72"), F("3.1"), F(".045"))
    )
    x = 2 * F(".2625") * t
    r = 1 - x * f
    den = 1 - eta * (x * v + x * x * q / (2 * r))
    assert den > 0
    b = 1 + x * el + (x * hp) ** 2 / r + eta * (root(al) + x * hp / r) ** 2 / den
    terms = (
        x * tr / 2 + p.residual(t, f) * sq + eta * (x * h + x * x * q / r) / (2 * den)
    )
    old = p.rates
    oldY = p.Y
    assert all(c >= 0 for _, c in old)
    p.rates = [(z * b, c) for z, c in old]
    p.Y = 51
    try:
        tail = p.leading(t, l)
    finally:
        p.rates = old
        p.Y = oldY
    mass = (r10 if j == 10 else r11) if d == 7 else m.grade(d, 2)
    return terms + tail - gamma * mass


@cache
def adjustment(step):
    u = F(step)
    w = 4 * u / 3
    return F(9, 10) * (
        F(3, 4) * (m.price(u, 1, r10) - m.price(u, 1, 38))
        + F(3, 32) * (m.price(w, 1, r10) + m.price(w, 1, r11) - 2 * m.price(w, 1, 38))
    )


@cache
def rowprice(n, y, b, x, t):
    w = 2 * F(".283") * t * f
    heat = F(".283") * t * tr + sq * (lg(1 / (1 - w)) - w) / (2 * f * f)
    h = b / (1 + b)
    hi = 1 / (4 * (1 - b * b)) + F(2, 1230)
    k = (hi + h) / 2
    r = root((hi - h) ** 2 / 4 + F(".0316") * k * k)
    d = (
        k * k * el
        + 2 * k * r * hp
        + f * r * r
        + 2 * F(".283") * t * (k * hp + f * r) ** 2 / (1 - w)
    )
    return heat + a.adj(b) + h * x / 2 + a.quartic(b) * a.K * x * x + t * d * x


def main(t, l):
    old = a.price
    a.price = rowprice
    a.ends.cache_clear()
    try:
        return a.cost(3, l, t)
    finally:
        a.price = old
        a.ends.cache_clear()


@cache
def setup(d):
    step = SCHEDULE[d]
    T = 210 + d
    m.schedule[T] = (step,) * 8
    fixed, r, ref = m.scalar(T, d, 2)
    t = F(T, 1000) * r
    return fixed + m.grade(d, 2) * (1 - r), ref, t


def cost(d, l):
    fixed, ref, t = setup(d)
    assert t <= F(".096")
    fee = t * F("13.51") / F(".096")
    if d == 8:
        v = main(t, l) + adjustment(SCHEDULE[d])
    else:
        z1, z2 = (rare(t, l, d, j) for j in (10, 11))
        v = max(z1, z2) + lg(1 + upper(-abs(z1 - z2)))
    rate = -float(fixed + fee + v) - (log(ref.numerator) - log(ref.denominator)) / 40
    print(d, float(t), float(fee), float(v), rate, flush=True)
    goal = F((0, 11300, 11000, 10600, 10300, 10000, 9720, 9270, 9370)[d], 100)
    assert ref * upper(ceil(10**5 * 40 * (fixed + fee + v + goal)) / F(10**5)) < 1
    return upper(-goal)


def check():
    assert F(".0025") * 1140 <= 3
    assert sum(F(3 ** (j - 1), factorial(2 * j)) for j in range(1, 6)) + F(
        2 * 3**5, factorial(12)
    ) < F(2, 3)
    for h in a.activities:
        u = h / (1 + h)
        pin = 126 * h / (123 * (1 + h) ** 3)
        v = pin / (1 + pin)
        assert max(0, 3 * (u + v) - 1) * F(".0025") * 1140 <= 24 * F(".05")
        assert v <= u <= F(1, 4)
        assert 1 / (4 * (1 - h * h)) + F(2, 1230) <= F(".283")
    assert root(F(".0251")) <= hp
    assert f >= F("3.0825") + F(".7729")


if __name__ == "__main__":
    check()
    total = (
        m.outside() + 40 * upper(-108) + sum(cost(d, F(23)) for d in range(8, 0, -1))
    )
    assert total * upper(F("92.36")) < 1
    print("total", -log(float(total)))
