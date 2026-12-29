from collections import Counter
from itertools import combinations
from math import ceil, comb, log2

from law import F, Q, p, rr
from projective import root

assert __debug__
cost = 4100
L = 2**129


def active(n):
    y = (n - 3312) // 8
    return (
        3312 <= n < 5712
        and y // 10 in (*range(12), 14, 15, *range(23, 30))
        and y % 10 >= 4
    )


def available(r, j):
    return sum(active(512 * i + 128 * r + j) for i in range(6, 11))


def key(j, s):
    return sum(((j >> q) & 1) << i for i, q in enumerate(s))


def rectangle(r, s, positions=None):
    other = [q for q in range(7) if q not in s]
    masks = [0] * (1 << len(s))
    if positions is None:
        positions = [j for j in range(128) if available(r, j) >= 2]
    for j in positions:
        masks[key(j, s)] |= 1 << key(j, other)
    group = Counter(masks)
    best = F(1)
    for i in range(1, len(group) + 1):
        for t in combinations(group, i):
            z = -1
            for x in t:
                z &= x
            n = sum(group[x] for x in t)
            for a, b in ((n, z.bit_count()), (z.bit_count(), n)):
                if a >= 2 and b >= 6:
                    best = min(
                        best, F(comb(b - 1, 4), 16 ** (4 * (3 * a - 4) * (b - 5)))
                    )
    return best


def masks():
    cells = {i for i in range(3312, 5712) if active(i)}
    assert len(cells) == 126 * 8
    assert 4096 * rr ** (128 * 126) < cost
    for r in range(4):
        covered = [j for j in range(128) if available(r, j)]
        assert len(covered) >= 112
        assert sum(available(r, j) >= 2 for j in range(128)) >= 64
        assert all(j in covered for j in range(16, 80))
        for i in range(7):
            assert all(sum((j >> i) & 1 == k for j in covered) >= 48 for k in (0, 1))
    const = cost * (F(10, L * L) + root(F(1, 16 ** (4 * 63)), 2))
    assert const < F(1, 2**238)
    span = cost * (F(5, L) + root(F(1, 16 ** (4 * (64 - 45))), 2))
    assert span < F(1, 2**110)
    forbid = 10 * F(Q - 1, p - 1) * 9**8 / L**2
    split = F(0)
    for r in range(4):
        bill = sum(
            forbid + root(rectangle(r, s), 4)
            for k in (1, 2, 3)
            for s in combinations(range(7), k)
        )
        split = max(split, cost * bill)
        print("row", r, "split bits", -log2(cost * bill))
    print("constant, span, split", *[-log2(z) for z in (const, span, split)])
    assert split < F(1, 2**68)
    ban = F(20, L)
    rate = F(0)
    for m in range(1, 17):
        h = 4 * m - 3 * (ceil(F(5 * m, 4)) - 1)
        t = 63 - 4 * m + h
        assert h >= 1 and 1 <= t <= 63
        rate += comb(16, m) * (ban + root(F(comb(63, t), 16 ** (4 * h * t)), 3))
    assert cost * rate < F(1, 2**90)
    doublets = comb(24, 11)
    exceptional = 2 * cost * doublets * F(1, 16 ** (4 * (64 - 44)))
    assert exceptional < F(1, 2**156)
    reg = F(2, Q * p**2) + F(10**6 + 6 * 44 * doublets, Q**2)
    total = reg + 7 * split / Q + const + (exceptional + span + cost * rate) / Q
    print("regular bits", -log2(total))
    assert total < F(1, 2**190)
    assert 2 * (20 - 11) <= 20 < 3 * (20 - 11)
    face = cost * (F(5, L) + root(F(2, 16 ** (4 * (48 - 32))), 2))
    assert 4 * face + F(4 * 16, Q) < F(1, 2**108)


if __name__ == "__main__":
    masks()
