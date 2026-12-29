import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, floor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import CYL, MASS, P, cos_range, power_up, root_up, sin_range, up

assert __debug__
BASE = Q(123, 500)
BUDGET = 165
digits = range(-8, 8)
PAIRS = tuple(
    (a, b, m)
    for (a, b), m in Counter(
        (abs(x + y), abs(x - y)) for x in digits for y in digits
    ).items()
)
assert len(PAIRS) == 80 and sum(m for _, _, m in PAIRS) == 256
qmin = Q(957, 1000)


def tilt(a):
    return (qmin**a + qmin ** (-a)) / 2, (qmin ** (-a) - qmin**a) / 2


TILTED = [tilt(a) for a in range(17)]
H = TILTED[-1][0]
HF = H / (1 + BASE * (H - 1))


def root3(n):
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    x += x**3 < n
    assert (x - 1) ** 3 < n <= x**3
    return x


def root_u(x, u):
    if u in (8, 16):
        for _ in range(u.bit_length() - 1):
            x = root_up(x * P)
        return x
    assert u == 12
    return root3(root_up(P * root_up(P * x)) * P * P)


def ctrig(x):
    l, h = cos_range(x)
    assert h - l <= 10**6
    return l, h


def itrig(a):
    h, s = TILTED[a]
    return (
        floor(h * P),
        ceil(s * P),
        floor(P * 2 * BASE * (1 - BASE) / (1 + BASE * (h - 1)) ** 2),
        floor(P * BASE**2 / (1 + BASE * (h - 1)) ** 2),
    )


def mincosminus(c, d):
    return max(0, c[0] - d[1], d[0] - c[1])


def maxmul(x, y):
    a, b = x
    c, d = y
    return max(a * c, a * d, b * c, b * d)


def loss(c, s, h, cp, sp):
    hl, su, m, n = h
    A = max(0, P - up(maxmul(c, cp), P))
    beta = up(maxmul((-s[1], -s[0]), sp), P)
    if beta <= 0:
        w = A
    elif beta * hl >= A * su:
        w = max(0, (hl * A - su * beta) // P)
    else:
        w = mincosminus(c, cp)
    sq = max(0, s[0], -s[1]) ** 2
    v = P - (m * w // P + n * sq // P**2)
    assert 0 <= v <= P
    return v


def high_coefs(u):
    r = BASE / (1 - BASE)
    out = []
    tail = 0
    for n, k, f, c in CYL:
        if n < 100:
            tail += c * HF**31 / MASS
        else:
            norm = comb(n, k) * r**k / (1 + r) ** n
            out.append((128 - n, ceil(P * c * HF ** len(f) / (MASS * norm))))
    return out, ceil(P * tail), root_u((1 << BUDGET) * P, u)


@cache
def coverage():
    return {u: high_coefs(u) for u in (8, 12, 16)}


def angular(j):
    if j >= 495:
        return P
    u = (
        16
        if j < 45 or j >= 484
        else 8
        if abs(j - 256) < 10 or abs(j - 341) < 15
        else 12
    )
    cs = tuple((ctrig(j * a), sin_range(j * a), itrig(a)) for a in range(17))
    coeffs, tail, rho = coverage()[u]
    tot = 0
    for i in range(128):
        cp = ctrig(i * 8)
        sp = sin_range(i * 8)
        w = [power_up(loss(c, s, h, cp, sp), u // 2) for c, s, h in cs]
        assert w[0] > 0
        l = root_u(up(sum(w[abs(a)] for a in digits), 16), u)
        b = root_u(up(sum(w[x] * w[y] * m for x, y, m in PAIRS), 256 * P), u)
        d = root_u(
            up(
                max(
                    sum(w[x] * m for x, y, m in PAIRS),
                    sum(w[y] * m for x, y, m in PAIRS),
                ),
                256,
            ),
            u,
        )
        assert 0 < min(l, b, d) <= max(l, b, d) <= P
        ex = max(up(P * P, l), up(d * P, b), root_up(up(P**3, b)))
        assert ex >= P
        for m, wgt in coeffs:
            assert 0 <= m <= 32
            norm = up(l**32 * b**48 * ex**m, P ** (79 + m))
            tot += up(wgt * norm, P)
    return min(P, tail + up(rho * tot, 128 * P))


def values():
    return tuple(angular(j) for j in range(40, 513))


if __name__ == "__main__":
    out = values()
    print(
        [
            (j, round(out[j - 40] / P, 6))
            for j in (40, 48, 64, 72, 80, 128, 256, 341, 384, 480, 496, 512)
        ]
    )
    data = "".join(f"{j + 40} {n}\n" for j, n in enumerate(out))
    dst = Path(__file__).with_name("angular.txt")

    if sys.argv[1:] == ["--emit"]:
        dst.write_text(data)
    assert dst.read_text() == data
