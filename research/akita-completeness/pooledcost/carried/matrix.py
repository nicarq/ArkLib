from math import comb
from collections import Counter
from fractions import Fraction as Q
from projection import prob

assert __debug__


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length()
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)


def order_gcd(f, g):
    while g:
        if f.bit_length() < g.bit_length():
            f, g = g, f
        else:
            f ^= g << (f.bit_length() - g.bit_length())
    return f.bit_length() - 1


def shifted():
    for N in range(2, 11):
        for l in range(N - 1):
            m = N - l - 2
            hist = Counter()
            for d in range(1 << N):
                f = d >> (m + 1)
                g = d & ((1 << (m + 1)) - 1)
                rows = [f << i for i in range(m + 1)] + [g << i for i in range(l)]
                r = rank(rows)
                if not f:
                    assert r == (l if g else 0)
                elif not g:
                    assert r == m + 1
                else:
                    j = order_gcd(f, g) + min(
                        l + 1 - f.bit_length(), m + 1 - g.bit_length()
                    )
                    assert r >= N - 2 - j and rank(rows + [g << l]) == N - 1 - j
                    hist[j] += 1
            for j, v in hist.items():
                assert v <= (2 ** (j + 1) - 1) * (2 ** (l - j + 1) - 1) * (
                    2 ** (m - j + 1) - 1
                )
    print("binary row spaces, both zero branches and divisor counts through width 10")


def high():
    N = 2048
    x = [((i * 743 + i * i * 8281) % 8) - 4 for i in range(N)]
    tape = [(i * 7 + i * i * 179) % 23 - 11 for i in range(N)]
    shifts = [16 * j for j in list(range(6)) + list(range(91, 106)) + [125, 127]]
    amps = [(-1) ** i * (1 + i % 2) for i in range(len(shifts))]

    def with_setup(x):
        b = [0] * (2 * N)
        for i, v in enumerate(x):
            if not v:
                continue
            for j, w in enumerate(tape):
                b[i + j] += v * w
        return b

    def reduced(z):
        return [x - y for x, y in zip(z, z[N:])]

    def mask(x):
        b = [0] * (2 * N)
        for j, a in zip(shifts, amps):
            for i, v in enumerate(x):
                b[i + j] += a * v
        return b

    a = mask(reduced(with_setup(x)))
    b = with_setup(reduced(mask(x)))
    for h in range(N):
        z = sum(
            v
            * (
                sum(tape[i] * x[N + h - i - j] for i in range(h + 1))
                if j > h
                else -sum(tape[i] * x[N + h - i - j] for i in range(h + 1, N))
            )
            for j, v in zip(shifts, amps)
        )
        assert a[N + h] - b[N + h] == z
    print(
        "both shift contributions against polynomial products for all 2048 scalar addresses"
    )


def colex():
    for n, k in [(8, 2), (10, 4), (12, 3)]:
        subsets = [i for i in range(1 << n) if i.bit_count() == k]
        dist = Counter(a ^ b for a in subsets for b in subsets)
        for x, w in dist.items():
            t = x.bit_count() // 2
            assert w == comb(2 * t, t) * comb(n - 2 * t, k - t)
        for i in range(n + 1):
            agree = sum(w for x, w in dist.items() if x % (1 << i) == 0)
            assert agree == sum(
                comb(i, j) * comb(n - i, k - j) ** 2 for j in range(k + 1)
            )
    assert max(prob(i) for i in range(28, 98)) < Q(28, 10**6)
    print(
        "support agreement and split-count checks, central bias below sqrt(28/1000000)"
    )


if __name__ == "__main__":
    shifted()
    colex()
    high()
