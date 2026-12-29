from fractions import Fraction as Q
from functools import cache
from math import comb

from plane import moments
from valuation import bound

assert __debug__


@cache
def cells(h, n, j):
    v = moments(h, 1)[::j]
    k = len(v)
    for _ in range(n.bit_length() - 1):
        v = [sum(comb(t, i) * v[t - i] * v[i] for i in range(t + 1)) for t in range(k)]
    return v


def deviation(n, j, u, a, b):
    def weights(x, y):
        return [1] + [p[x] * p[y] for p in u]

    def m(x, y):
        w = weights(x, y)
        return [
            sum(v * p for v, p in zip(row, w))
            for row in zip(*[cells(h, n, j) for h in (2, 4, 8, 16)])
        ]

    s = m(a - a % 2, b - b % 2)
    t = m(a + a % 2, b + b % 2)

    def cap(i):
        l, r = 0, 9521
        while r - l > 1:
            h = (l + r) // 2
            if s[i] * t[i] * 2**296 <= (n * (2 * h) ** j) ** (2 * i):
                r = h
            else:
                l = h
        return r, i

    return min(cap(i) for i in range(1, len(s)) if i * j % 2 == 0)


def main():
    u = [bound(i) for i in range(3)]
    u[2][2] = Q(1, 1 << 129)
    for a, b in [(2, 2), (4, 4), (6, 6), (7, 5), (7, 6), (8, 5), (8, 6)]:
        for n in [128, 64]:
            print(
                "cross",
                a,
                b,
                n,
                [deviation(n, j, u, a, b) for j in [1, 2, 4]],
                flush=True,
            )
    for a in range(8):
        early = [t for t in range(60) if t % 8 == a]
        late = [t for t in range(65, 109) if t % 8 == a]
        assert len(early) == 7 + (a < 4)
        assert len(late) == 5 + (1 <= a <= 4)
        for t in early:
            assert any(
                256 * t <= 6 * p and 6 * p + 5 < 256 * t + 256 for p in range(2560)
            )
        for t in late:
            assert any(
                256 * t <= 16768 + 11 * r and 16768 + 11 * r + 10 < 256 * t + 256
                for r in range(1024)
            )
    assert Q(101, 100) * (
        60 * Q(1, 2**158) + 60 * 44 * Q(1, 2**40958) + 27 * Q(101, 100) * Q(1, 2**148)
    ) < Q(1, 2**143)


if __name__ == "__main__":
    main()
