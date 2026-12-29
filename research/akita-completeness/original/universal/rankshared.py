import itertools
from fractions import Fraction as F
from math import comb, log2

Q = 2**32 - 99
assert __debug__


def packet_lengths(j, upper):
    h = Q // 2
    L = 8**j
    if upper:
        t = 8 ** (11 - j)
        a, b = divmod(Q, t)
        return [(a, t - b), (a + 1, b)]
    lo = (4 * (L - 1) // 7 - h) % L
    hi = (4 * (L - 1) // 7 + h) % L
    return [(L - lo, 1), (hi + 1, 1), (L, (Q - (L - lo) - (hi + 1)) // L)]


def accuracy():
    loss = 0
    for j in range(2, 11):
        for upper in (True, False):
            groups = packet_lengths(j, upper)
            assert sum(a * b for a, b in groups) == Q
            M = 8 ** (j - 1)
            breaks = sorted(
                {1, M} | {z for n, _ in groups for z in (n % M + 1, M - n % M)}
            )
            miss = 0
            for x, y in itertools.pairwise(breaks):
                w = 0
                for n, c in groups:
                    a, b = divmod(n, M)
                    w += F(n * c, Q) * F(
                        M * M * a * (a - 1 + (x <= b) + (M - x <= b)), n * n
                    )
                miss += max(0, F(37, 50) - w) * F(y - x, M)
            loss = max(loss, miss)
    return loss


def power(r):
    d = F(21, 128)
    g = F(37, 50)
    e = accuracy()

    def mass(i):
        return sum(comb(i, j) * (-d) ** j * comb(2 * j, j) for j in range(i + 1))

    return sum(
        comb(44, i) * g**i * (1 - g + e) ** (44 - i) * mass(i) ** r for i in range(45)
    )


print("loss", float(accuracy()))
for r in range(1, 10):
    v = power(r)
    print(r, -log2(v))
    assert v * (1 << (3 * r)) <= 1

for r in [0, 1, 2, 3, 4, 5, 10, 11]:
    C = list(range(64 * r // 3, (64 * r + 63) // 3 + 1))
    Fcols = [c for c in C if 3 * c >= 64 * r and 3 * c + 2 < 64 * r + 64]
    B = Fcols[:4] + Fcols[-4:]
    rows = []
    for t in range(110):
        blocks = {}
        for c in B:
            o = 256 * t + c - 16768
            if 0 <= o < 11264:
                for j in range(8):
                    i, l = divmod(8 * o + j, 11)
                    blocks.setdefault(i, []).append(l)
        if blocks:
            assert sum(len(a) for a in blocks.values()) == 64
            assert all(
                a == list(range(len(a))) or a == list(range(11 - len(a), 11))
                for a in blocks.values()
            )
            rows.append(len(blocks))
    assert len(rows) == 44
    assert sum(rows) == 336
    h = 3 * (44 * (4096 - 1968) - 64 * sum(rows))
    print(r, sum(rows), h // 44)
    assert h > 4917 * 44
