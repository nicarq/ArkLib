"""Exact arithmetic for the L4 charge of planes.md, section 1.

Everything is a Fraction. Upper bounds are rounded up and allowances down
when printed. Inputs are the constants of admissionlaw/orbit.md.
"""
from fractions import Fraction as F
from math import comb

S = 776026197
G = F(9927, 10000)
E0 = F(149, 10**6)
N = 4096
E_STAR = 25033103
SUFFIX = 192 * 224
ROW9 = 1029572
PARTIAL_MEAN = 12 * (6 * 224 * 171 // 2 + 224 * 2)


def e_a(a):
    return F(S, 31) * (1 - E0 - (1 - a) / G)


def theta(a):
    return 31 * G / (S * (1 - a))


def tangent(t):
    a = 1 / ((1 - t) ** (N - 1) * (1 + (N - 1) * t))
    b = F(N) / (1 + (N - 1) * t)
    return a, b


def allowed_x(target, u3):
    best = (F(-1), None)
    for i in range(1, 4000):
        t = F(i, 1000 * N)
        a, b = tangent(t)
        x = (target - a * u3) / b
        if x > best[0]:
            best = (x, t)
    return best


def up(x, digits):
    s = 10 ** digits
    return float(-((-x * s) // 1) / s)


def down(x, digits):
    s = 10 ** digits
    return float((x * s) // 1 / s)


assert F(31 * E_STAR, S) <= 1 and E0 >= F(148352, 10**9)
print("constants S %d g %s e0 %s N %d" % (S, G, E0, N))
print("allowance levels: a, E_a rounded down, theta rounded up (per energy unit), a^N rounded up")
levels = [F(98, 100), F(99, 100), F(995, 1000), F(997, 1000)]
for a in levels:
    ea = e_a(a)
    assert ea < E_STAR
    print("  a %s E_a %d theta %.4e a^N %.3e" % (a, ea // 1, up(theta(a), 12), float(a ** N)))

print("selection: Pr[H3 or H4] <= A*U3 + B*X with X = E[1_R E_c 1_pass f(E4)], eta = 0")
print("target, U3, pivot 4096t, A, B, allowed X (rounded down)")
u3 = F(4, 1000)
rows = []
for target in [F(5, 1000), F(75, 10000), F(1, 100)]:
    x, t = allowed_x(target, u3)
    a, b = tangent(t)
    assert a * u3 + b * x <= target
    rows.append((target, x))
    print("  %s %s %.3f %.6f %.1f %.4e" % (target, u3, float(N * t), up(a, 6), up(b, 1), down(x, 12)))

print("allowed expected excess M = (X - a^N)/theta in energy units (rounded down)")
for target, x in rows:
    line = []
    for a in levels:
        m = (x - a ** N) / theta(a)
        line.append("a=%s: %.4f" % (a, down(m, 4)))
    print("  target %s  " % target + "  ".join(line))

print("allowance u0 = E_a - suffix - p0 - t0, suffix %d" % SUFFIX)
scenarios = [
    ("images at 12 x row 9 bound, partials at uniform mean", 12 * ROW9, PARTIAL_MEAN),
    ("images at measured maximum 11,109,811, partials at uniform mean", 11109811, PARTIAL_MEAN),
    ("images at measured maximum, partials at twice the uniform mean", 11109811, 2 * PARTIAL_MEAN),
]
for name, t0, p0 in scenarios:
    print("  " + name)
    for a in levels:
        print("    a %s u0 %d" % (a, (e_a(a) - SUFFIX - p0 - t0) // 1))
