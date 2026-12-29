import itertools
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, log

import fewangle as a
import onerow as m
import plainprice as p
from projection import lg
from signtier import upper
from tileprice import coeff, directions

assert __debug__
B = F(".2625")
K = 2
D = 10640
DT = 7025
Y = 51
SCHEDULE = (0, 56, 62, 66, 70, 70, 72, 74, 94)
G = (0, 75, 72, 68, 66, 65, 62, 59, 0)


def masks():
    rays = directions()
    h = F(1, 4)
    u = F(9, 100)
    R = 12
    val = 0
    z = coeff(rays, F(0))
    for i in range(R * 4):
        x = h * i
        y = x + h
        z1 = coeff(rays, y) * upper(-y * y / (4 * u))
        val += h * y / (4 * u) * (z + z1)
        z = z1
    val *= upper(h * h / (16 * u))
    assert 31 - R / (2 * u) < -1 and R >= 1
    tot = val + R / u * z
    tail = 192 * tot**4 * upper(-2660 * u)
    edges = [0, 2660, 5000, 5500, 6000, 6450, 6900, 7300, 7700, 7936]
    inc = [y - x for x, y in itertools.pairwise(edges)]
    assert sorted(inc, reverse=True) == inc
    assert 4 * edges[1] == D and edges[-1] == 4 * 31 * 64
    for k in range(2, len(inc)):
        y = edges[k] / F("33.6")
        z = 4 * k
        tail += 3 * comb(64, k) * upper(z - y) * (y / z) ** z
    print("tail", -log(float(tail)))
    assert tail * upper(100) < 1
    assert F(1456 * sum(d * d for d in inc), 64 * 12152 * 4) * F(2048, 1888) < DT


def rare(t, l, d, j):
    f = F("3.05")
    tr = 130
    sq = 84
    gamma = F((58 if j == 10 else 76) if d == 7 else G[d], 100)
    eta = gamma / (1 - gamma)
    h, al = (F(".6"), F(".137")) if j == 10 else (F("2"), F(".045"))
    x = 2 * B * t
    r = 1 - x * f
    v = 1 - eta * x * h / (2 * r)
    assert v > 0
    b = 1 + eta * al / v
    terms = x * tr / 2 + p.residual(t, f) * sq + lg(1 / v)
    old = p.rates
    assert all(c >= 0 for _, c in old)
    oldY = p.Y
    p.rates = [(z * b, c) for z, c in old]
    p.Y = Y
    try:
        tail = p.leading(t, l)
    finally:
        p.rates = old
        p.Y = oldY
    mass = (r10 if j == 10 else r11) if d == 7 else m.grade(d, 2)
    return terms + tail - gamma * mass


r10 = F("36.5")
r11 = F("31")


def adjustment(step):
    u = F(step)
    w = 4 * u / 3
    return F(9, 10) * (
        F(3, 4) * (m.price(u, 1, r10) - m.price(u, 1, 38))
        + F(3, 32) * (m.price(w, 1, r10) + m.price(w, 1, r11) - 2 * m.price(w, 1, 38))
    )


def main(t, l):
    a.D = F(".16")
    a.FMAX = F("3.05")
    a.profiles[0] = (130, 84, 18)
    return a.cost(0, l, t)


@cache
def setup(d):
    step = SCHEDULE[d]
    T = 200 + d
    m.schedule[T] = (step,) * 8
    fixed, r, ref = m.scalar(T, d, 2)
    t = F(T, 1000) * r
    return fixed + m.grade(d, 2) * (1 - r), ref, t


def cost(d, l):
    fixed, ref, t = setup(d)
    h = F(85, 4 * 10**6)
    b = 2 * t * h * D * K
    y = F(ceil(10**5 * t / (1 - b)), 10**5)
    assert y <= F(".105")
    fee = (
        -1090 * t
        + y * 615
        + t * 1888 * 12152 * h * (1 + F(DT, D) * (lg(1 / (1 - b)) / b - 1))
    )
    if d == 8:
        v = main(y, l) + adjustment(SCHEDULE[d])
    else:
        z1, z2 = (rare(y, l, d, j) for j in (10, 11))
        v = max(z1, z2) + lg(1 + upper(-abs(z1 - z2)))
    rate = -float(fixed + fee + v) - (log(ref.numerator) - log(ref.denominator)) / 40
    print(d, float(y), float(fee), float(v), rate, flush=True)
    goal = F((0, 11400, 11100, 10700, 10400, 10100, 9800, 9314, 9273)[d], 100)
    assert ref * upper(ceil(10**5 * 40 * (fixed + fee + v + goal)) / F(10**5)) < 1
    return upper(-goal)


if __name__ == "__main__":
    masks()
    error = m.outside() + 40 * (upper(-100) + upper(-108))
    total = error + sum(cost(d, F(47, 2)) for d in range(8, 0, -1))
    assert total * upper(F("92.19")) < 1
    print("total", -log(float(total)))
