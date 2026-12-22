import json
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path
from time import monotonic

from chunks import BAD, DENSITY, bands, ceilq, channel, count, folded, layers, mixed

N = 12


def deg(a):
    return a.bit_length() - 1


@cache
def gcd(a, b):
    while b:
        if deg(a) < deg(b):
            a, b = b, a
        if b:
            a ^= b << (deg(a) - deg(b))
    return a


def basic(n, m):
    t = [[1] + [0] * n]
    for r in range(N):
        u = t[-1] + [0]
        t.append([m * (j * u[j - 1] + (n - j) * u[j + 1]) for j in range(n + 1)])
    return t


def family(kind):
    n, m = [(8, 1), (8, 2), (4, 2)][kind]
    count = basic(n, m)
    rows = defaultdict(lambda: [0] * (N + 1))
    for a in range(1 << n):
        p, q = ((a, 0), (a, ((a & 15) << 4) + (a >> 4)), (a + (a << 4), 0))[kind]
        key = (gcd(p, q), max(deg(p), deg(q)))
        rr = rows[key]
        for i, t in enumerate(count):
            rr[i] += t[a.bit_count()]
    assert sum(row[12] for row in rows.values()) == (m * n) ** 12
    return rows


@cache
def merge(g, v, x, y):
    return gcd(g, x), max(v, y)


def nonzero(table):
    return {k: [(i, n) for i, n in enumerate(row) if n] for k, row in table.items()}


def combine(D, E):
    result = defaultdict(lambda: [0] * (N + 1))
    S = nonzero(E)
    B = [[comb(i + j, i) for j in range(N + 1)] for i in range(N + 1)]
    for (g, v), a in nonzero(D).items():
        for (x, y), b in S.items():
            if a[0][0] + b[0][0] > N:
                continue
            vals = result[merge(g, v, x, y)]
            for i, s in a:
                for j, t in b:
                    if i + j > N:
                        break
                    vals[i + j] += B[i][j] * s * t
    return result


def dist():
    block = combine(combine(family(1), family(2)), family(0))
    half = combine(block, block)
    whole = combine(half, half)
    for r in range(13):
        z, D = bands(r)
        assert sum(row[r] for row in whole.values()) == 128**r
        assert whole[0, -1][r] == 128**r * z
        counts = defaultdict(int)
        for (g, v), row in whole.items():
            if g:
                counts[(g & -g).bit_length() - 1, v] += row[r]
        assert all(128**r * f == counts[k] for k, f in D.items())
    return whole


@cache
def single(n, k, e):
    if n <= 46:
        return Q(comb(n, k))
    assert 0 <= e <= 23 < n // 2 + 1
    v = folded(n, k)
    return Q(sum(comb(e, j) * v[j] for j in range(e + 1)), 2**e)


@cache
def profile(u, v, d):
    assert 0 <= u <= d <= v < 8

    def alone(s):
        ans = 0
        for n, k in layers():
            retained = count(n, (s + v) % 128, 16 + v - u)
            e = max(retained - (d - u), *(count(n, (s + j) % 128, 16) for j in (u, v)))
            assert 0 <= e <= min(n, 16 + v - d)
            ans += single(n, k, e)
        return ceilq(ans * DENSITY / 2**98 + BAD)

    return max(alone(s) for s in range(0, 128, 8))


def run():
    start = monotonic()
    table = dist()
    old = json.loads(Path("counts.json").read_text())
    print("states", len(table), "time", round(monotonic() - start, 3), flush=True)
    B = []
    for r in range(13):
        z, T = bands(r)
        a = b = z
        rank = defaultdict(int)
        for (g, v), row in table.items():
            if not g or not row[r]:
                continue
            u = (g & -g).bit_length() - 1
            prev = channel(0, u, v)
            one = min(profile(u, v, deg(g)), prev)
            a += Q(row[r], 128**r) * one
            rank[16 + v - deg(g)] += row[r]
        b += sum(min(channel(0, *k), mixed(*k)[1]) * q for k, q in T.items())
        print(
            r,
            float(a),
            float(b),
            [round(rank[k] / 128**r, 4) for k in range(16, 24)],
            flush=True,
        )
        B.append(str(max(a, b)))
        assert max(a, b) <= Q(old[0][r])
    Path("counts.json").write_text(json.dumps([B, *old[1:]]) + "\n")


if __name__ == "__main__":
    run()
