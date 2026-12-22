import json
import subprocess
from fractions import Fraction as Q
from functools import cache
from math import ceil
from pathlib import Path

from chunks import BAD, DENSITY, channel, count, layers, mixed, shifts
from quarter2 import aligned_even, many
from quartic import STARTS, patterns
from span import ceilq, deg, dist, profile, single

SCALE = 10**15


@cache
def two_choices(u, v):
    pairs = set()
    for i in range(8):
        for j in range(i + 1, 8):
            for b in range(16):
                windows = []
                for a, z in [(i, j), (j, i)]:
                    t = v if z == (a + 1) % 8 else u
                    windows.append((t, (b - 2 * a) % 16))
                (x, k), (y, l) = windows
                assert shifts(8 * k + x, 16).isdisjoint(shifts(8 * l + y, 16))
                pairs.add(tuple(sorted(windows)))
    return sorted(pairs)


@cache
def many_choices(u, v):
    ans = set()
    for a in range(1, 255):
        if a.bit_count() < 3:
            continue
        seg = []
        for i in range(8):
            if not a >> i & 1:
                continue
            if not a >> ((i + 1) % 8) & 1:
                seg.append((16, u - 16 * i))
            elif not a >> ((i - 1) % 8) & 1:
                seg.append((16, v - 16 * i))
            else:
                seg.append((16 + u - v, u - 16 * i))
        seg.sort(reverse=True)
        assert seg[1][0] == 16
        assert len(set().union(*(shifts(i, h) for h, i in seg))) == sum(
            h for h, i in seg
        )
        for k in range(0, 128, 8):
            ans.add(tuple(sorted((h, (k + i) % 128) for h, i in seg[:3])))
    return sorted(ans)


@cache
def three(u, v):
    return (
        DENSITY
        * max(
            sum(
                aligned_even(n, k, tuple(sorted(count(n, i, h) for h, i in t)))
                for n, k in layers()
            )
            for t in many_choices(u, v)
        )
        / 2**98
        + 3 * BAD
    )


@cache
def parity(u, v):
    return many(u, v)[0], three(u, v), many(u, v)[1]


def costs(word, data):
    if not word:
        return 1, 1, 1
    odd = [t for taps in word for t, c in taps if c % 2]
    if not odd:
        times = [t for taps in word for t, c in taps]
        u, v = min(times), max(times)
        c = min(mixed(u, v)[1], channel(0, u, v))
        return c, c, channel(1, u, v)
    a, b, c = parity(min(odd), max(odd))
    p, q = min(data), max(data)
    total = max(data[x][k] + data[y][l] for (x, k), (y, l) in two_choices(p, q))
    window = (
        DENSITY * (Q(606001, 10**9) + Q(999394, 10**6) * Q(total, 2 * SCALE)) + 2 * BAD
    )
    return min(a, window), min(a, b), c


def multi():
    cases = {r: patterns(r) for r in (1, 2)}
    words = sorted(set().union(*cases.values()))
    price = {r: [Q(0)] * 3 for r in cases}
    with open("project.in") as f, open("windows.out", "w") as g:
        subprocess.run(["./quartic", "--windows"], stdin=f, stdout=g, check=True)
    with open("windows.out") as f:
        for j, w in enumerate(words):
            data = {}
            times = [t for taps in w for t, c in taps]
            if w:
                for t in (min(times), max(times)):
                    i, h, *row = map(int, next(f).split())
                    assert i == j and h == t and len(row) == 16
                    assert all(0 <= x <= SCALE for x in row)
                    if h in data:
                        assert data[h] == row
                    data[h] = row
            for k, x in enumerate(costs(w, data)):
                for r in cases:
                    price[r][k] += cases[r][w] * x
        assert not f.read()
    for r, group in cases.items():
        price[r] = [ceil(10**9 * x / sum(group.values())) for x in price[r]]
        print("two through full power", r, price[r])
    return price


@cache
def with_start(u, v, d, s):
    ans = Q(0)
    for n, k in layers():
        z = max(
            count(n, (s + v) % 128, 16 + v - u) + u - d,
            count(n, (s + u) % 128, 16),
            count(n, (s + v) % 128, 16),
        )
        ans += single(n, k, z)
    a = ceilq(ans * DENSITY / 2**98 + BAD)
    assert a <= profile(u, v, d)
    return min(a, channel(0, u, v))


def exact():
    old = [[Q(y) for y in row] for row in json.loads(Path("moments.json").read_text())]
    p = multi()
    singles = json.loads(Path("single.json").read_text())
    slots = dist()
    rows = []
    for index, s in enumerate(STARTS):
        vals = [Q(0)] * 13
        for (g, v), r in slots.items():
            per = with_start(deg(g & -g), v, deg(g), s) if g else 1
            for t, z in enumerate(r):
                vals[t] += Q(z, 128**t) * per
        vals.extend(Q(singles[k][index], 10**9) for k in ("1", "2"))
        assert all(x <= y for x, y in zip(vals, old[0], strict=True))
        rows.append(vals)
    for j in (0, 1, 2):
        k = 1 + int(j == 2)
        vals = old[k][:13] + [Q(p[r][j], 10**9) for r in (1, 2)]
        assert all(x <= y for x, y in zip(vals, old[k], strict=True))
        rows.append(vals)
    Path("exact.json").write_text(json.dumps([list(map(str, row)) for row in rows]))
    print("exact priors", len(rows))


if __name__ == "__main__":
    exact()
