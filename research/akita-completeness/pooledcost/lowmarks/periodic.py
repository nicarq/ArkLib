from collections import Counter
from fractions import Fraction as F
from math import comb

import counts as C
from counts import B


def rot(a, i):
    return (a << i | a >> (8 - i)) & 255


def space(cols):
    vals = {0}
    for c in cols:
        if c and c not in vals:
            vals |= {a ^ c for a in vals}
    return vals


def rk(vals):
    return len(vals).bit_length() - 1


rotations = [[rot(i, j) for j in range(8)] for i in range(256)]
ranks = [rk(space(x)) for x in rotations]


def sums(seq):
    out = [0]
    for x in seq:
        out += [y ^ x for y in out]
    return out


def params(a, b):
    A = rotations[a]
    B = rotations[b]
    D = [A[i] ^ rot(B[i], 4) for i in range(8)]
    W = [(A[i] >> i << i) ^ rot(B[i] >> i << i, 4) for i in range(8)]
    Z = space([255] + D)
    r = max(ranks[a], ranks[b])
    l = rk(space([255] + D + W)) - rk(Z)
    return r, l, tuple(i for i, d in enumerate(sums(W)) if d in Z)


def pool():
    return [
        (a, b, *params(a, b))
        for a in range(256)
        for b in range(256)
        if 0 < max(ranks[a], ranks[b]) <= 6
    ]


def exact(a, k):
    L = sums(rotations[a])

    def H(y):
        t = [
            sum(
                ((y >> j) & 1) * ((a >> ((i - j) % 4)) & 1) for j in range(i + 1, i + 5)
            )
            % 2
            for i in range(4)
        ]
        h = sum(x << i for i, x in enumerate(t))
        return min(h, 15 - h)

    u = 8 * k
    forced = set()
    vals = Counter()
    for n, t in C.layers():
        if n < 100:
            break
        m = max(0, min(8, n - u))
        fixed = sum(1 << (j - u) for j in forced if u <= j < u + 8)
        free = [
            sum(i < n and not u <= i < u + 8 for i in range(j, 128, 4))
            for j in range(4)
        ]
        f = 0
        for x in forced:
            f ^= rot(a, x % 4)
        hist = Counter({(0, f): 1})
        for j, z in enumerate(free):
            e = Counter()
            for (d, h), r in hist.items():
                for l in range(min(z, t - d) + 1):
                    e[d + l, h ^ (rot(a, j) if l % 2 else 0)] += r * comb(z, l)
            hist = e
        for y in range(1 << m):
            w = H(y | fixed)
            for (d, h), r in hist.items():
                if d + y.bit_count() == t:
                    vals[h ^ L[y], w] += r
        forced.add(n)
    assert sum(vals.values()) == sum(comb(n, t) for n, t in C.L)
    return F(max(vals.values()) + B - sum(vals.values()), B)


def verify():
    stats = Counter()
    for a, b, r, l, K in pool():
        if r + l >= 7:
            continue
        assert r <= 3 and a == b and rot(a, 4) == a
        vals = [exact(a, k) for k in range(16)]
        assert max(vals) < F(334, 1000) and sum(vals) / 16 < F(249, 1000)
        print(a, float(max(vals)), float(sum(vals) / 16))
        stats[a] = 1
    assert set(stats) == {51, 85, 102, 153, 170, 204, 255}
    print("periodic special", len(stats))


if __name__ == "__main__":
    verify()
