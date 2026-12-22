from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, ceil

from guide import root
from parity import kraw, layers
from spancount import bands, cost
from lowprofile import DENSITY, BAD, ceilq


@cache
def folded(n, k):
    raw = [abs(kraw(n, k, w)) for w in range(n // 2 + 1)]
    v = [max(raw[j:]) for j in range(len(raw))]
    for j in range(len(v) - 3, -1, -1):
        v[j] = max(v[j], 2 * v[j + 1] - v[j + 2])
    assert all(x >= y >= 0 for x, y in zip(v, v[1:]))
    assert all(abs(kraw(n, k, w)) <= v[min(w, n - w)] for w in range(n + 1))
    return v


@cache
def aligned(n, k, counts, isolated):
    d = sum(counts)
    assert d <= n
    a = folded(n, k)
    if isolated and n > 46:
        assert d <= 16
        vals = a[: d + 1]
    else:
        vals = [a[min(i, d - i)] for i in range(d + 1)]
    assert all(2 * y <= x + z for x, y, z in zip(vals, vals[1:], vals[2:]))
    den = 1 << max(counts)
    jumps = Counter()
    for c in counts:
        j = 0
        for i in range(c):
            j += comb(c, i) * (den >> c)
            jumps[j] += 1
    total = x = u = 0
    for y, q in sorted(jumps.items()):
        total += vals[u] * (y - x)
        x = y
        u += q
    total += vals[u] * (den - x)
    assert u == d
    return Q(total, den)


@cache
def shifts(start, length):
    return frozenset((start - j) % 128 for j in range(length))


@cache
def count(n, start, length):
    return sum(j < n for j in shifts(start, length))


@cache
def candidates(u, v):
    doubles = set()
    seen = 0
    for mask in range(1, 255):
        active = [i for i in range(8) if mask >> i & 1]
        if len(active) < 2:
            continue
        segments = []
        for a in active:
            if not mask >> ((a + 1) % 8) & 1:
                segments.append(u - 16 * a)
            elif not mask >> ((a - 1) % 8) & 1:
                segments.append(v - 16 * a)
        assert len(segments) >= 2
        x, y = segments[:2]
        assert not shifts(x, 16) & shifts(y, 16)
        doubles.add((x % 8, (y - x) % 128))
        seen += 1
    assert seen == 246
    return sorted(doubles)


@cache
def mixed(u, v):
    def alone(s):
        ans = 0
        for n, k in layers():
            d = max(count(n, (s + j) % 128, 16) for j in (u, v))
            ans += aligned(n, k, (d,), True)
        return ans

    def given(starts, length):
        assert (
            len(set().union(*(shifts(j, length) for j in starts)))
            == len(starts) * length
        )
        return sum(
            aligned(n, k, tuple(sorted(count(n, j, length) for j in starts)), False)
            for n, k in layers()
        )

    single = max(alone(s) for s in range(0, 128, 8))
    two = max(
        given((x + s, (x + s + y) % 128), 16)
        for x, y in candidates(u, v)
        for s in range(0, 128, 8)
    )
    six = max(
        given(tuple((8 * j + u - 16 * a) % 128 for a in range(6)), 16 + u - v)
        for j in range(16)
    )

    def adjusted(x, m):
        return ceilq(x * DENSITY / 2**98 + m * BAD)

    return adjusted(single, 1), adjusted(two, 2), adjusted(six, 6)


def channel(kind, u, v):
    previous = cost(kind, u, v)
    single, two, six = mixed(u, v)
    if kind == 0:
        return min(previous, max(single, two))
    if kind == 1:
        return min(previous, six)
    return previous


@cache
def charges():
    result = [[] for _ in range(3)]
    for r in range(13):
        z, dist = bands(r)
        for i, row in enumerate(result):
            row.append(z + sum(w * channel(i, *pair) for pair, w in dist.items()))
    return result


if __name__ == "__main__":
    assert __debug__
    import json
    from pathlib import Path

    assert DENSITY == Q(2**32, 4294967197) ** 256
    assert sum(comb(n, k) for n, k in layers()) == 2**98
    rows = charges()
    for i, row in enumerate(rows):
        print(
            "parity moment class and ceilings in billionths",
            i,
            *(ceil(10**9 * v) for v in row),
        )
    Path("counts.json").write_text(
        json.dumps([[str(v) for v in row] for row in rows]) + "\n"
    )
