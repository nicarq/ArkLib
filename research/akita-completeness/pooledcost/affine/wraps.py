from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, lcm, log2

Q = 2**32 - 99


def ceildiv(a, b):
    return -(-a // b)


def types(j, sign, q=Q):
    M = q // 2
    n = 8**j
    a = -(4 if sign == 1 else 3) * ((n - 1) // 7)
    b = (3 if sign == 1 else 4) * ((n - 1) // 7)
    for l in range(ceildiv(-M - b, n), ceildiv(-M - a, n) + 1):
        for h in range((M - b) // n, (M - a) // n + 1):
            lo = max(a, -M - l * n, M - (h + 1) * n + 1)
            hi = min(b, -M - (l - 1) * n - 1, M - h * n)
            if lo <= hi:
                yield (l, h, lo, hi)


@cache
def ways(intervals, S):
    t = S - sum((a for a, b in intervals))
    pairs = [b - a + 1 for a, b in intervals]
    return sum(
        (-1) ** bits.bit_count() * comb(z + 3, 3)
        for bits in range(16)
        if (z := (t - sum(pairs[i] for i in range(4) if bits >> i & 1))) >= 0
    )


@cache
def outcomes(A, B):
    stats = {}
    for ds in product(range(-4, 4), range(-4, 4), range(-3, 5), range(-3, 5)):
        vals = tuple(
            sorted(((ceildiv(a - x, 8), (b - x) // 8) for (a, b), x in zip(A + B, ds)))
        )
        key = (sum(ds), vals)
        stats[key] = stats.get(key, 0) + 1
    return stats


def laws(j, q=Q):
    n = 8**j
    R = set()
    for arr in product(
        list(types(j, 1, q)),
        list(types(j, 1, q)),
        list(types(j, -1, q)),
        list(types(j, -1, q)),
    ):
        if arr[0] > arr[1] or arr[2] > arr[3]:
            continue
        vals = tuple(x[:2] for x in arr)
        lo = sum(x[2] for x in arr)
        hi = sum(x[3] for x in arr)
        for wrap in (-1, 0, 1):
            for t in range(ceildiv(wrap * q - hi, n), (wrap * q - lo) // n + 1):
                total = ways(vals, t)
                if total == 0:
                    continue
                acc = {}
                for (d, p), num in outcomes(vals[:2], vals[2:]).items():
                    if (t - d) % 8 == 0:
                        acc[d] = acc.get(d, 0) + num * ways(p, (t - d) // 8)
                assert sum(acc.values()) == total
                low = min(acc)
                dist = tuple(
                    F(acc.get(i, 0), total) for i in range(low, max(acc) + 1, 8)
                )
                R.add(min(dist, dist[::-1]))
    return R


def conv(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, t in enumerate(a):
        for j, u in enumerate(b):
            out[i + j] += t * u
    return out


def moments(ps):
    den = lcm(*(p.denominator for p in ps))
    vals = [int(p * den) for p in ps]
    result = [F(1), max(ps)]
    t = [1]
    for i in range(1, 7):
        t = conv(t, vals)
        result.append(F(sum(x * x for x in t), den ** (2 * i)))
    return result


def constants():
    result = []
    for j in range(10):
        laws_j = laws(j)
        tests = [moments(p) for p in laws_j]
        worst = [max(a) for a in zip(*tests)]
        print(j, len(laws_j), [round(-log2(x), 5) for x in worst])
        result.append(worst)
    return [max(x) for x in zip(*result)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions to check the certificate")
    m = constants()
    print("worst", m)
