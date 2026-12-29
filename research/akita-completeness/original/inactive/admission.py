import sys
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, pairwise
from math import isqrt
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "universal"))
from bands import fixed_lists
from cellcaps import TARGET, M, profile
from orderprice import U, counts, up

assert __debug__
UNIT = 50 * 10**9
K = 1024
SHIFT = 44
RATES = (
    1,
    2,
    3,
    4,
    6,
    8,
    12,
    16,
    24,
    32,
    48,
    64,
    96,
    128,
    192,
    256,
    384,
    512,
    768,
    1024,
    1536,
    2048,
    3072,
    4096,
    6144,
    8192,
    12288,
    16384,
    24576,
    32768,
    49152,
    65536,
)
DELTA = Q(1, TARGET)
CX = 5320
CZ = 7950
PX = 7100
PZ = 840
FIELD = Q(2**32, 2**32 - 99)
EX = 8451
EZ = 13145
assert TARGET**4 < 2**33
assert FIELD**1280 < Q(10001, 10000)
assert (TARGET * Q(10001, 10000)) ** K <= 2**EX
assert (24 * TARGET * Q(10001, 10000)) ** K <= 2**EZ


def powers():
    result = []
    v = 1 << (SHIFT * K)
    for i in range(K):
        x = v << i
        for _ in range(K.bit_length() - 1):
            x = isqrt(x)
        assert x**K <= v << i < (x + 1) ** K
        result.append(x)
    result.append(2 << SHIFT)
    return result


def convex(table):
    g = [table[14]] * 2
    for y in table[2:]:
        g.append(max(y, 2 * g[-1] - g[-2]))
    slopes = [v - u for u, v in pairwise(g)]
    assert min(slopes) >= 0 and slopes == sorted(slopes)
    assert g[-1] >= 512 * 10**9
    lines = {m: 50 * (g[j] - m * j) for j, m in enumerate(slopes)}
    return g, slopes, tuple(lines), tuple(lines.values())


def opening():
    a = [1]
    for _ in range(16):
        v = [0] * (len(a) + 64)
        for i, w in enumerate(a):
            if w:
                for x in range(-8, 8):
                    v[i + x * x] += w
        a = v
    assert sum(a) == 2**64
    return a[: PZ + 1]


def bucket(prices, step):
    return tuple(
        (min(i + step, len(prices)) - 1, s)
        for i in range(0, len(prices), step)
        if (s := sum(prices[i : i + step]))
    )


LOW = powers()
X = bucket(counts(1, PX + 1), 100)
Z = bucket(opening(), 7)


def cut():
    miss = 1 - Q(sum(w for c, w in X), 2**512)
    other = 1 - Q(sum(w for c, w in Z), 2**64)
    assert 0 <= miss and 0 <= other
    return Q(10001, 10000) * (800 * miss + 24 * 640 * other)


def ceilroot(a, b, d):
    if not a:
        return 0
    lo, hi = 0, 1
    while hi**d * b < a:
        hi *= 2
    while hi - lo > 1:
        z = (lo + hi) // 2
        if z**d * b < a:
            lo = z
        else:
            hi = z
    return hi


R = 1 << 20


def logmgf(row, bits, parts):
    den = 16 * UNIT * parts
    top = row[-1][0]
    vector = []
    for r in RATES:
        scale = r * K
        j = up(scale * top, den) // K
        total = len(row)
        for y, w in row:
            e, t = divmod(up(scale * y, den), K)
            total += w * (LOW[t] + 1) >> (j - e)
        power = total.bit_length() - 1 - SHIFT
        assert power >= 0
        i = bisect_left(LOW, up(total, 1 << power))
        assert i <= K
        vector.append((power + j - bits) * K + i)
    return tuple(vector)


def column_table(table):
    _, slopes, gradients, offsets = convex(table)

    @cache
    def ratios(alpha, k):
        return tuple(
            (k - 1) * m * ceilroot(m * R ** (k - 1), alpha, k - 1) + alpha * R
            for m in gradients
        )

    @cache
    def charge(alpha, x, k, cap):
        if not k or x == cap or not x:
            return tuple(m * x for m in gradients)
        assert 0 < x < cap
        pivot = bisect_left(gradients, up(alpha * cap ** (k - 1), x ** (k - 1)))
        part = tuple(up(x * c, k * R) for c in ratios(alpha, k)[:pivot])
        if pivot == len(gradients):
            return part
        fee = up(alpha * (x**k - cap**k), k * x ** (k - 1))
        return part + tuple(m * cap + fee for m in gradients[pivot:])

    def hull(intercepts):
        starts = []
        lines = []
        for m, c in zip(gradients, intercepts, strict=True):
            while lines:
                l, b = lines[-1]
                start = up(b - c, m - l)
                if len(lines) == 1 or start > starts[-1]:
                    starts.append(start)
                    break
                lines.pop()
                starts.pop()
            lines.append((m, c))

        def value(x):
            m, c = lines[bisect_right(starts, x)]
            return m * x + c

        return value

    @cache
    def column(low, middle, high, base, n, o):
        constant = base + 50
        factors = []
        for d, _, _, l, _ in low:
            if not l:
                constant += d
            else:
                constant += 4816
                factors.append((d - 4816, l, M - 4816))
        for _, m, _, _, k in middle:
            factors.append((m, k, M))
        for _, _, h, _, k in high:
            factors.append((h, k, M))
        center = n * CX + o * CZ
        p = (constant - 50 + sum(f[0] for f in factors) + center) // 50
        alpha = max(1, slopes[min(p, len(slopes) - 1)])
        controls = [charge(alpha, *f) for f in factors]
        g = hull(
            [
                c + m * constant + sum(v)
                for c, m, v in zip(offsets, gradients, zip(*controls), strict=True)
            ]
        )
        if not n + o:
            return (g(0), (), ())
        parts = 2 * n + 7 * o
        paid_moments = ()
        opening_moments = ()
        if n:
            points = [(2 * g(center + up((x - CX) * parts, 2)), w) for x, w in X]
            paid_moments = logmgf(points, 512, parts)
        if o:
            points = [(7 * g(center + up((14 * x - CZ) * parts, 7)), w) for x, w in Z]
            opening_moments = logmgf(points, 64, parts)
        return 0, paid_moments, opening_moments

    return column


column = column_table(U)


@cache
def layout(rows, h):
    n = [0] * 64
    u = [0] * 64
    blocks = []
    openings = []
    for b, unpaid in rows:
        main = []
        if b == 6:
            u[b] += 1
        else:
            openings.append(b)
        for i in range(10):
            j = (30 + 10 * b + i) % 64
            if i in unpaid:
                u[j] += 1
                continue
            n[j] += 1

            if i == h and b != 29:
                blocks.append([j])
            else:
                main.append(j)
        blocks.append(main)
    assert max(n) <= 3
    assert len(rows) <= 10

    def expand(B):
        return tuple(8 * j + r for j in B for r in range(8))

    desc = tuple(
        (M * u[j // 8] + 224 * (80 <= j < 272), n[j // 8], int(j // 8 in openings))
        for j in range(512)
    )
    return desc, tuple(map(expand, blocks)), tuple(expand([j]) for j in openings)


def block(cols, positions, index, extra):
    m = zip(*(cols[j][index] for j in positions), strict=True)
    return min(
        up(16 * UNIT * (extra + sum(v)), K * r) for r, v in zip(RATES, m, strict=True)
    )


def bill(G, h, charges):
    rows = tuple(sorted((b, tuple(sorted(v))) for b, v in charges.items()))
    desc, blocks, openings = layout(rows, h)
    r = profile(G)
    c = [column(r[j], r[j - 1], r[j - 2], *d) for j, d in enumerate(desc)]
    return (
        sum(t[0] for t in c)
        + sum(block(c, v, 1, EX) for v in blocks)
        + sum(block(c, v, 2, EZ) for v in openings)
    )


def exclusions():
    high = Q(48 * 2048, 2**30)
    prior = Q(1, 2**50) + Q(46, 10**9)
    bases = Q(1, 2**16)
    projections = Q(13 + 16, 10**6)
    opening_price = Q(72 + 17, 10**6) + Q(80 * 36, (2**32 - 99) ** 4)
    return high + prior + bases + projections + opening_price + cut()


def total():
    lost = exclusions()
    assert lost < Q(251, 10**6)
    assert (lost + DELTA) * 256 < Q(907, 1000)
    assert Q(907 + 85, 1000) == Q(992, 1000)
    assert Q(1, 2**7) < Q(907, 1000)
    print("conditional mass", float(lost + DELTA))


def replay():
    total()
    count = 0
    worst = []
    for G in combinations(range(1013, 1024), 2):
        count += sum(1 for h in range(10) for _ in fixed_lists(G, h))
        result = max(
            (bill(G, h, c), h, i)
            for h in range(10)
            for i, c in enumerate(fixed_lists(G, h))
        )
        s, h, i = result
        print(G, h, i, up(s, 50 * 512), flush=True)
        worst.append((s, G, h, i))
    assert count == 2225
    assert max(worst)[0] <= 944525381 * 512 * 50
    print(column.cache_info(), max(worst))
    assert max(worst)[0] * 40 <= 39 * UNIT * 512


if __name__ == "__main__":
    replay()
