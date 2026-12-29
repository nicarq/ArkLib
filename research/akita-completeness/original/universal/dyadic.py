from fractions import Fraction as Q
from functools import cache
from math import comb

from valuation import bound, table

assert __debug__

K = 192
co = [[comb(i, j) for j in range(i + 1)] for i in range(K + 1)]


def mul(a, b):
    return tuple(
        sum(k * x * y for k, x, y in zip(c, a, b[len(c) - 1 :: -1]))
        for c in co[: len(a)]
    )


def rep(a, n):
    assert n > 0 and n.bit_count() == 1
    for _ in range(n.bit_length() - 1):
        a = mul(a, a)
    return a


def twice(a):
    return tuple(x << j for j, x in enumerate(a))


def part(h, l, p):
    z = [(x - 8) ** 2 * 2 - 43 for x in range(p, 16, 2 * h)]
    t = [sum(x**k for x in z) for k in range(K + 1)]
    assert all(v % len(z) == 0 for v in t)
    a = tuple(v // len(z) for v in t)
    return rep(a, l)


def mixed(h, l, p):
    a = part(h, l // 4, p)
    b = twice(a)
    return mul(mul(a, b), mul(b, b))


@cache
def local(h, l):
    if h == 16:
        return rep(tuple(85**k for k in range(K + 1)), l)
    z = tuple(x + y for x, y in zip(part(h, l, 0), part(h, l, h)))
    assert all(x >= 0 and x % 2 == 0 for x in z)
    return tuple(x // 2 for x in z)


@cache
def cell(h, l):
    if l > 32:
        z = tuple(x + y for x, y in zip(mixed(h, l, 0), mixed(h, l, h)))
        assert all(x >= 0 and x % 2 == 0 for x in z)
        return rep(tuple(x // 2 for x in z), 128 // l)
    s = local(h, l)
    b = twice(s)
    return rep(mul(mul(s, b), mul(b, b)), 32 // l)


@cache
def stats(h, l, n, d):
    return rep(cell(h, l)[::d], n)


blocks = {
    0: (1, 8),
    16: (1, 16),
    24: (1, 32),
    28: (1, 128),
    31: (2, 1),
    32: (2, 2),
    64: (2, 4),
    128: (2, 8),
    144: (4, 1),
    160: (4, 2),
    192: (4, 4),
    256: (4, 8),
    272: (8, 1),
    288: (8, 2),
    320: (8, 4),
    384: (16, 1),
}


def binary(s):
    n = 32 - s
    v = [comb(32 // n, i) if i % 2 == 0 else 0 for i in range(1 + 32 // n)]
    while n > 1:
        v = [
            sum(x * y for i, x in enumerate(v) for j, y in enumerate(v) if i + j == k)
            for k in range(len(v) * 2 - 1)
        ]
        n //= 2
    assert sum(v) == 2**s
    return {
        m: 98 * m
        + s
        - sum(y * table(128, 4 * i)[31] ** m for i, y in enumerate(v)).bit_length()
        for m in range(2, 13, 2)
    }


@cache
def probabilities():
    out = {}
    for a in range(3):
        for s in (16, 32, 64, 128):
            out[128 * a + s] = {
                m: (x.denominator // x.numerator).bit_length() - 1
                for m, x in bound(a, s).items()
            }
    out[128][2] = 98
    for r, costs in out.items():
        if r >= 256:
            costs[2] = 129
    for s in (24, 28, 31):
        out[s] = binary(s)
    assert set(out) == set(blocks) - {0}
    return out


@cache
def cost(m, r):
    return max(
        [0]
        + [
            b
            for j, s in probabilities().items()
            if j <= r
            for k, b in s.items()
            if k <= m
        ]
    )


def moment(tr, n, d):
    bits = {r: sum(cost(m, r) for m in tr) for r in blocks}
    return [
        sum(Q(w, 1 << bits[r]) for r, w in zip(blocks, a))
        for a in zip(*(stats(h, l, n, d) for h, l in blocks.values()))
    ]


def cap(n, d, tr):
    def adj(s):
        return moment([m + (m % 2) * s for m in tr], n, d)

    return price(n, d, adj(-1), adj(1))


def price(n, d, a, b):

    def solve(i):
        v = Q(2**296) * a[i] * b[i]

        left, right = 0, 9521
        while right - left > 1:
            x = (left + right) // 2
            if v <= (n * (2 * x) ** d) ** (2 * i):
                right = x
            else:
                left = x
        return right, i

    lim, i = min(solve(i) for i in range(1, len(a)) if not (i * d % 2))
    assert lim <= 9520 and 2**296 * a[i] * b[i] <= (n * (2 * lim) ** d) ** (2 * i)
    return lim, i


cases = [(m,) for m in (4, 6, 8, 10, 12)] + [
    (2, 2),
    (4, 4),
    (6, 6),
    (7, 5),
    (7, 6),
    (8, 5),
    (8, 6),
    (2,) * 4,
    (2,) * 5,
    (2,) * 6,
    (4,) * 3,
]


def main():
    for tr in cases:
        print(tr, [cap(n, d, tr) for n in (128, 64) for d in (1, 2, 4)], flush=True)

    for e in (2, 4, 6, 8):
        row = []
        for n in (128, 64):
            for j in (1, 2, 4):
                a = moment((e, 2, 2), n, j)
                b = moment((e, 2, 2, 2), n, j)
                row.append((price(n, j, a, a), price(n, j, a, b)))
        print("split", e, row, flush=True)


if __name__ == "__main__":
    main()
