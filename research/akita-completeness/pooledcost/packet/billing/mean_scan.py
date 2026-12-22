import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb
from pathlib import Path

assert __debug__
C = 14336 * 1024
QUOT = {}
for line in Path("slice-gains.log").read_text().splitlines():
    a = line.split()
    if len(a) == 12:
        QUOT[int(a[0]), int(a[1])] = int(a[6])
MID = (0, 0, 0, 1799, 4254, 6007, 7048, 7625, 7995)


def put(z, t, g):
    z[t % 64] = max(z[t % 64], g)


def high(z, r, g=9519):
    for j in range(8):
        put(z, 28 + 8 * r + j, g)


@cache
def base(i, full, gain, edge):
    z = [0] * 64
    for j in (*range(4), 22, 23, *range(27, 47), *range(48, 52), *range(53, 64)):
        put(z, j, 4236)
    for t, g in [
        (12, 6042),
        (13, 6042),
        (15, 3582),
        (18, 4204),
        (21, 4205),
        (26, 3944),
        (52, 1812),
    ]:
        put(z, t, g)
    for t in range(6, 10):
        put(z, t, 1888)
    for b in range(8) if full else [i // 128]:
        start = 1123 + 11 * b
        for c, n in Counter((start + j) // 8 for j in range(11)).items():
            if n >= 2:
                put(z, 3 * c, QUOT[b, c])
            put(z, 3 * c + 1, MID[n - int(c == (start + 10) // 8)])
        a = 153 if b >= 2 or full else 152
        for c in range(a, a + 32):
            put(z, 3 * c, gain if full or 153 <= c <= 183 else edge)
    for j in range(11):
        r, c = divmod(16768 + 11 * i + j, 256)
        put(z, 3 * c, 9519)
        put(z, 3 * c + 1, 7801)
        put(z, 2 * r, 8231)
        put(z, 2 * r + 1, 8231)
        if r < 109:
            high(z, r)
    return tuple(z)


def basic(i, full, gain, r, free, edge):
    z = list(base(i, full, gain, edge))
    if free:
        high(z, 5, 9333)
    else:
        high(z, 3)
        high(z, 4)
        put(z, 22, 9519)
    high(z, r)
    if r < 55:
        put(z, 22 + (r >= 27), 9519)
    if i >= 384 and not full:
        put(z, 24, 9519 if r >= 55 else 4236)
    return z


def pay(q):
    return 16 * sum(q)


def bonus(q, r, i, j):
    if r and i % 128 >= 3 and j % 128 >= 3:
        put(q, 52, 8321)
        put(q, 55, 9419)
    return pay(q)


def scan(g1, g2, g8, edge):
    all8 = (C,)
    count = 0
    for i in range(256, 384):
        rows = {(16768 + 11 * i + j) // 256 for j in range(11)}
        other = [-1] if len(rows) > 1 else [r for r in range(8) if r != min(rows) % 8]
        for r in range(60):
            for free in [False, True]:
                z = basic(i, True, g8, r, free, edge)
                for w in other:
                    y = z.copy()
                    if w >= 0:
                        high(y, w)
                    all8 = min(all8, (pay(y), i, r, free, w))
                    count += 1
    assert count == 103920
    arr = []
    for i in range(1024):
        for r in range(60):
            for free in [False, True]:
                arr.append((pay(basic(i, False, g1, r, free, edge)), i, r, free))
    assert len(arr) == 122880
    best = (all8[0], "eight", *all8[1:])
    seen = checks = 0
    memo = {}
    for h, i, r, f in sorted(arr):
        if h >= best[0]:
            break
        seen += 1
        z = basic(i, False, g1, r, f, edge)
        y = z.copy()
        if (16768 + 11 * i) // 256 == (16778 + 11 * i) // 256 <= 81:
            put(y, 24, 9519)
        put(y, 52, 2966)
        best = min(best, (bonus(y, r, i, i), "one", i, r, f))
        tag = (i, r % 8, r < 27, r < 55, r == 0, f)
        if tag not in memo:
            other = (C, -1)
            alt = basic(i, False, g2, r, f, edge)
            for j in range(i + 1, 1024):
                checks += 1
                gain = g1 if j // 128 == i // 128 else g2
                w = list(map(max, z if gain == g1 else alt, base(j, False, gain, edge)))
                other = min(other, (bonus(w, r, i, j), j))
            memo[tag] = other
        u, j = memo[tag]
        best = min(best, (u, "several", i, r, f, j))
    print(
        "initial",
        len(arr),
        count,
        "full minimizer",
        all8,
        "refined",
        seen,
        checks,
        "minimum",
        best,
    )
    return best[0]


def calculate():
    assert scan(7430, 7430, 7188, 6991) == 7133696
    one, two, many, eight, edge = json.loads(Path("mean-gains.json").read_text())
    gain = scan(min(one, two, many), min(two, many), eight, max(6991, edge))
    e = Q(1, 2**41) + 2 * Q(comb(64, 3), 2**35)
    a = Q(1441 * 1442, 2**30) + Q(1, 2**25)
    reserve = e * gain + a * 16 * (3582 + 4204 + 4205)
    selected = ceil(
        (C - gain + reserve * Q(1000421, 10**6)) * Q(5000000001, 5000000000)
    )
    print("gain", gain, "raw", ceil(C - gain + reserve), "selected", selected)
    middle = ceil(Q(9833414917 * 1024, 2 * 10**6))
    print("middle", middle, "joint mean", middle + selected)


if __name__ == "__main__":
    calculate()
