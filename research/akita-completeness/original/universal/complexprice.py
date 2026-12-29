import sys
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import CYL, MASS, P, exp_up, mag, power_up, root_up, up
from colexratio import logupper

assert __debug__
GRID = 10**15
RATES = {
    (s, j): (a, b, c)
    for s, j, a, b, c in (
        map(int, r.split())
        for r in Path(__file__).with_name("rates.txt").read_text().splitlines()
    )
}


@cache
def choose(n, k):
    rows = tuple(
        tuple(comb(i, l) * comb(n - i, k - l) for l in range(k + 1))
        for i in range(n + 1)
    )
    assert all(sum(r) == comb(n, k) for r in rows)
    return rows


def optional(x, y):
    p = [(1, 0)]
    for _ in range(31):
        a, b = p[-1]
        p.append((a * x - b * y, a * y + b * x))
    out = []
    for n, k, _, _ in CYL:
        v = []
        den = GRID**k
        cs = [
            (a * GRID ** (k - i), b * GRID ** (k - i))
            for i, (a, b) in enumerate(p[: k + 1])
        ]
        for row in choose(n, k):
            re = sum(a * m for (a, b), m in zip(cs, row, strict=True))
            im = sum(b * m for (a, b), m in zip(cs, row, strict=True))
            v.append(up(P * root_up(re * re + im * im), den))
        out.append(v)
    return out


def vertex(x, y, slopes):
    h = up(P * root_up(x * x + y * y), GRID)
    poly = optional(x, y)
    suffix = [0] * (CYL[-1][0] + 1)
    for q in reversed(range(2, len(CYL))):
        n = CYL[q][0]
        prev = CYL[q - 1][0]
        assert len(suffix) == n + 1 and prev > n
        values = [0] * (prev + 1)
        for t, (u, v) in enumerate(zip(poly[q], suffix, strict=True)):
            for b in (0, 1):
                val = u + (up(h * v, P) if b else v)
                for d in range(prev - n):
                    ix = t + b + d
                    values[ix] = max(values[ix], val)
        suffix = values
    assert [n for n, k, f, c in CYL[:3]] == [126, 122, 121]
    assert len(suffix) == 123

    def powers(s, n):
        y = [P]
        for i in range(n):
            y.append((y[-1] * (P + s)) // P)
        return y

    a, b, c = [powers(s, n) for s, n in zip(slopes, (123, 3, 1), strict=True)]
    bound = P
    for i in range(124):
        for bit in (0, 1):
            k = i - bit
            if not 0 <= k <= 122:
                continue
            row = poly[1][k] + (up(h * suffix[k], P) if bit else suffix[k])
            for j in range(4):
                for last in (0, 1):
                    raw = poly[0][i + j] + (up(h * row, P) if last else row)
                    bound = max(bound, up(raw * P**3, a[i] * b[j] * c[last] * MASS))
    return bound


def shifted(z, b):
    return z[0] - b, z[1] - b


def estimate(s, j, z):
    slopes = [v * (P // 10**12) for v in RATES[(s, j)]]
    assert 0 <= slopes[2] <= slopes[1] <= slopes[0] < P
    dx, dy, _ = z[-1]
    x, y = (dx[0] * GRID // P), (dy[0] * GRID // P)
    h = vertex(x, y, slopes)
    x *= P // GRID
    y *= P // GRID
    den = isqrt((x - P) ** 2 + y**2)
    assert den > 0
    N = [[Q(0)] * 4]
    for X, Y, _ in z[1:]:
        base = mag(shifted(X, x), shifted(Y, y))
        delta = mag(shifted(X, P), Y)
        rates = [Q(P * base + (P + t) * delta, P * den) - 1 for t in slopes + [0]]
        assert all(0 <= v <= 1 for v in rates)
        L = [logupper(v) for v in rates]
        assert L == sorted(L, reverse=True)
        N.append(L)
    m = 12 * sum(c * max(v[0] - v[i] for v in N) for i, c in enumerate((0, 3, 1, 1)))
    assert m > 0
    mu = max(0, (1 - Q(exp_up(-m), P)) / m)
    r = []
    for a, b, c, d in N:
        ex = a - mu * (5 * a - 3 * b - c - d) / 128
        assert ex >= 0
        r.append(Q(ceil(P * ex), P))
    return power_up(h, 12), tuple(r)
