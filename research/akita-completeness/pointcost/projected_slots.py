from collections import Counter
from functools import cache
from math import isqrt

from all_openings import F, Q, T, ceil, comb


def ceil_sqrt(x):
    return F(isqrt(ceil(x * 2**512) - 1) + 1, 2**256)


@cache
def code(n, r):
    if r == n:
        return (1,) + (0,) * n
    if r == 0:
        return tuple(comb(n, i) for i in range(n + 1))
    k = n // 2
    out = [0] * (n + 1)
    if r >= k:
        for i, w in enumerate(code(k, r - k)):
            out[2 * i] = w
    else:
        for i, w in enumerate(code(k, r)):
            for j in range(k - i + 1):
                out[i + 2 * j] += (w << i) * comb(k - i, j)
    assert sum(out) == 2 ** (n - r)
    return tuple(out)


@cache
def pairs(v):
    a = code(128, v)
    return sum(
        a[2 * j] * comb(2 * j, j) * comb(128 - 2 * j, 31 - j) for j in range(1, 32)
    )


@cache
def probability(bits, slots):
    prev = F(0)
    total = F(0)
    for v in range(1, 128, 8):
        r = (128 - v) // 8
        n = 4 * bits
        term = F(2**n, 2 ** ((4 * r + 64 * (bits - 1)) * slots))
        assert term >= prev
        mass = min(1, F(pairs(v), 2**196))
        total += mass * (term - prev)
        prev = term
    return F(1, 2**98) + ceil_sqrt(total * F(2**32, Q) ** 2048)


def witnesses(bits, d):
    return 4 * (2 ** (bits * d) - 2 ** ((bits - 1) * d)) // 2 ** (bits - 1)


def union(bits, slots):
    n = sum(comb(128, d) * witnesses(bits, d) for d in range(1, 5))
    return 12 * T * probability(bits, slots) * n


def coverage():
    counts = []
    for b in range(12):
        profile = []
        for i in range(1024):
            slots = [
                ((16768 + 11 * i + s) // 256, s)
                for s in range(11)
                if 3 * ((16768 + 11 * i + s) % 256) // 64 == b
            ]
            n = max(Counter(r for r, s in slots).values(), default=0)
            fresh = any((8 * s) % 11 <= 2 for r, s in slots)
            profile.append((n, fresh))
        counts.append(
            (
                sum(n > 0 for n, f in profile),
                sum(n >= 2 for n, f in profile),
                sum(f for n, f in profile),
                sum(f or n >= 2 for n, f in profile),
            )
        )
    minima = tuple(min(z) for z in zip(*counts))
    assert minima == (124, 116, 112, 120)
    print("minimum root row choices by one, two, no-top, two or no-top", minima)
    print("sufficient active root counts", tuple(1025 - x for x in minima))


def caps():
    eps = F(9, Q**4)
    den = F(Q, Q - 128 * 99)
    v = F(1513, 4)
    assert F(sum((2 * d * d - 43) ** 2 for d in range(-8, 8)), 16 * 4) == v
    m4 = F(sum((2 * d * d - 43) ** 4 for d in range(-8, 8)), 16 * 16)
    assert m4 < 3 * v * v
    assert F(99 * 9520, Q) + eps * 224 * 1200 < F(1, 1000)
    assert max(eps * (224 * 1200) ** j for j in (2, 4)) < F(1, 10**6)
    print(
        "second caps for 416, 1568 and one weight 224",
        *[ceil(den * v * w + F(1, 1000)) for w in (416, 1568, 224**2)],
    )


def test():
    assert 24 * 64**4 < Q
    for bits, slots in ((2, 1), (3, 1), (2, 2)):
        p = probability(bits, slots)
        n = sum(comb(128, d) * witnesses(bits, d) for d in range(1, 5))
        cost = union(bits, slots)
        print(
            "bits, slots, witnesses, single bound times 1e36, union times 1e24",
            bits,
            slots,
            n,
            ceil(p * 10**36),
            ceil(cost * 10**24),
        )
    assert union(2, 1) < F(232, 10**9)
    assert union(3, 1) < F(172, 10**17)
    assert union(2, 2) < F(197, 10**21)
    coverage()
    caps()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    test()
