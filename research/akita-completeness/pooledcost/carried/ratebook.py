from sweep import *
from pathlib import Path
from math import ceil
from scalar import simplex
import subprocess
from collections import defaultdict
import sys


def bound_high(u):
    return centered(
        296 + up(1286 * u, 10**6),
        28672,
        ceil(Q(189, 155) * (Q(14 * 8 * u, 10**5) + 11)),
        ceil(Q(189, 155) * (Q(1774 * 14 * 8 * u, 10**8) + 11)),
    )


def table(high_bound, tag):
    data(high_bound, tag)
    with open(tag + ".in") as f, open(tag + ".out", "w") as z:
        subprocess.run(["./sweep"], stdin=f, stdout=z, check=True)


def make():
    for u in [
        25000,
        50000,
        100000,
        150000,
        200000,
        300000,
        400000,
        500000,
        600000,
        700000,
        860160,
    ]:
        table(bound_high(u), "hi" + str(u))
        Path(f"hi{u}.in").unlink()
        print("generated", u, flush=True)


def menu(slope):
    db = defaultdict(list)
    prev = 0
    for u in [
        25000,
        50000,
        100000,
        150000,
        200000,
        300000,
        400000,
        500000,
        600000,
        700000,
        860160,
    ]:
        for h, c, l, r, v, sl, *fees in gettable("hi" + str(u)):
            if sl != slope:
                continue
            key = 0 if not h else 3 if h == 2 else 1 + c
            for i, f in enumerate(fees):
                db[key, i, l, r].append((v, prev, f))
        prev = u
    return db


def raw(db, b):
    out = defaultdict(list)
    for (g, i, l, r), L in db.items():
        out[g, i].append((l, r, [(u, f - b * h) for u, h, f in L]))
    return out


@cache
def table_mu():
    with open("counts.json") as src:
        rows = json.load(src)
    assert len(rows) == 3 and all(len(row) == 13 and Q(row[0]) == 1 for row in rows)
    return [[Q(value) for value in row] for row in rows]


def dual(vals, ki):
    if len(vals) == 1:
        return vals[0]
    mu = table_mu()[ki]
    x = [Q(64 - h, 64) for h in range(129)]
    center = min(vals)
    width = max(max(vals) - center, 1)
    A = [[1] + [float(mu[k] - z**k) for k in range(1, len(mu))] for z in x]
    B = [1.0 - (v - center) / width for v in vals]
    result = simplex(A, B)
    cc = [0] + [max(0, round(v * width)) for v in result[1:]]
    cc[0] = max(
        ceil(v - sum(c * z**k for k, c in enumerate(cc) if k and c))
        for v, z in zip(vals, x)
    )
    return ceil(sum(c * m for c, m in zip(cc, mu)))


def integrate(meta, gg, band, ki):
    rows = meta[gg, band]
    ab = (
        [0]
        if gg == 3
        else [0, *[int(750 * 1.6**k) for k in range(9)]]
        if gg > 0
        else [0, *[int(3600 * 1.37**k) for k in range(14)]]
    )
    out = []
    for a in ab:
        vals = []
        for l, r, L in sorted(rows):
            assert l == len(vals)
            peak = max(v - a * u for u, v in L)
            vals.extend([peak] * (r - l))
        z = dual(vals, ki)
        assert z >= -200000000
        out.append((a, z))
    return out


def relations(slope, beta):
    L = raw(menu(slope), beta)
    nums = {}
    with open(f"cert{slope}.txt", "w") as f:
        print(slope, beta, file=f)
        for g, i, k in product(range(4), range(4), [0, 2]):
            v = integrate(L, g, i, k)
            nums[g, i, k] = v
            print(len(v), *[a for pair in v for a in pair], file=f)
    print(slope, beta, nums[0, 3, 0], flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "make":
        make()
    elif sys.argv[1] == "bind":
        for s, beta in [
            (3, 3400),
            (4, 2350),
            (5, 1700),
            (6, 1400),
            (7, 1100),
            (8, 1000),
        ]:
            relations(s, beta)
