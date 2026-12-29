from fractions import Fraction as F
from itertools import combinations, product
from math import comb

assert __debug__
q = 2**32 - 99
eta = F(2**32, q)


def conv(x, y):
    a = [0] * (len(x) + len(y) - 1)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            a[i + j] += u * v
    return a


def choose(k):
    return [comb(k, i) for i in range(k + 1)]


def window(n):
    acc = [0] * (2 * (n + 7) + 1)
    for l in range(n):
        part = [0] * (2 * (l + 8) + 1)
        for w in range(1 << l, 2 << l, 2):
            count = [0] * (l + 9)
            for z in range(1 << l):
                x = z
                for i in range(8):
                    x = 2 * x + (x & (w >> 1)).bit_count() % 2
                count[x.bit_count()] += 1
            part = [a + b for a, b in zip(part, conv(count, count))]
        part = [(n - l) * a for a in conv(part, choose(2 * (n - l - 1)))]
        acc = [a + b for a, b in zip(acc, part)]
    return list(map(min, acc, choose(2 * (n + 7))))


def fail(n):
    p = window(n)
    step = (2 * (n + 7) + 7) // 8
    t = 16 // step
    masks = [set(range(8 * j, 8 * j + len(p) - 1)) for j in range(0, t * step, step)]
    assert max(set.union(*masks)) < 128 and len(set.union(*masks)) == t * (len(p) - 1)
    a = choose(128 - t * (len(p) - 1))
    for i in range(t):
        a = conv(a, p)
    return F(a[31], 2**98)


def star(n, x):
    return {x} | {x ^ 2**j for j in range(n)}


def raw(g):
    return {16768 + 11 * g + i - 109 * 256 for i in range(11)}


def geometry():
    for g, h in combinations(range(1013, 1024), 2):
        for r in range(6):
            occ = {3 * c + j - 64 * r for c in raw(g) | raw(h) for j in range(3)}
            if not (occ & set(range(64))):
                continue
            available = [
                {3 * c - 64 * r for c in raw(t) if 3 * c // 64 == r} for t in (g, h)
            ]
            assert max(map(len, available)) >= 2 or any(
                star(6, x) - occ for x in set.union(*available)
            )
    assert len(set.union(*(star(3, x) for x in [0, 7, 8, 15]))) == 16
    assert len(star(4, 0) | star(4, 15)) == 10
    assert 128 * 2048 + 11 * (256 + 2048 + 2048 + 256) + 1792 == 153 * 2048 + 1280
    for r, centers in [(7, [43, 46]), (8, [20, 5])]:
        active = {3 * c - 64 * r for c in range(153, 185) if 3 * c // 64 == r}
        used = set()
        for x in centers:
            rem = (64 * r + x) % 3
            assert rem == 9 - r
            if rem == 1:
                assert x - 1 in active
                used.add(x - 1)
            L = (star(6, x) & active) - used
            assert len(L) == (5 if x == 43 else 4)
            used.update(L)
    assert 29 * 1024 + 64 == 12288 + 3520 + 109 * 128
    assert 15 * 1024 + 416 == 12288 + 109 * 32


def face():
    weights = {}
    for rows in combinations(product(range(2), repeat=4), 4):
        exps = tuple(map(sum, zip(*rows)))
        a, b, c = [[r[j] - rows[0][j] for j in range(3)] for r in rows[1:]]
        d = (
            a[0] * (b[1] * c[2] - b[2] * c[1])
            + a[1] * (b[2] * c[0] - b[0] * c[2])
            + a[2] * (b[0] * c[1] - b[1] * c[0])
        )
        weights[exps] = weights.get(exps, 0) + abs(d)
    assert max(weights.values()) == 24 and 24 * 112**4 < q


def run():
    geometry()
    face()
    p1, p2, p3 = [fail(n) for n in (4, 8, 12)]
    print("mask failure 1-3", *(float(z) for z in (p1, p2, p3)))
    s = F(15, 128)
    t = F(15, 2048)
    f = lambda v: v**3 + p3 * v**2 + p2 * v + p1
    bits = 8 * eta**256 * (f(s * s / 16) + f(s * s))
    rawcost = 48 * eta**2048 * t**4
    opening = 8 * (
        eta**2048 * F(15, 32) ** 22 + F(44, q**4) + 24 * eta**16 * F(23, 2**16) ** 2
    )
    tail = F(2 * 2**256, q**256) + 8 * eta**2048 * t**4
    total = rawcost + bits + opening + tail + F(1, 2**1136)
    print(
        "raw bits opening tail total",
        *(float(z) for z in (rawcost, bits, opening, tail, total)),
    )
    assert total < F(72, 10**6)
    assert bits + rawcost + tail + F(1, 2**1136) < F(48, 10**6)


if __name__ == "__main__":
    run()
