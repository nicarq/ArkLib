from functools import cache
from math import ceil, log2

from blocklow import CUTS, DEGREES, ROWS, Q, cost, lazy, subgroup
from dyadic import mul, stats

assert __debug__


@cache
def moment(d, t, width):
    h, l = subgroup(t)
    if width == 3:
        return mul(stats(h, l, 16, d), stats(h, l, 32, d))
    return stats(h, l, width * 16, d)


def cap(d, late, width, m):
    n = 16 * width
    big = 2 ** (16 * width) * max(lazy(m // 2), Q(1, 2 ** cost(m, 256)))
    bins = []
    prev = (0,) * len(moment(d, 0, width))
    j = 0
    for t in CUTS:
        a = cost(late - late % 2, j) + cost(late + late % 2, j)
        direct = Q(1, 2 ** (a // 2))
        if a % 2:
            direct *= Q(708, 1000)
        raw = big + Q(1, 2 ** (cost(m, 128) + cost(4, j - 256)))
        raw += Q(1, 2 ** cost(4, j - 128))
        row = moment(d, t, width)
        assert all(x >= y for x, y in zip(row, prev, strict=True))
        bins.append((direct * min(raw, 1), tuple(x - y for x, y in zip(row, prev))))
        prev = row
        j = t + 1
    candidates = []
    for i in range(1, len(prev)):
        if i * d % 2:
            continue
        p = sum(v * z[i] for v, z in bins) * 2**148
        u = ceil(
            2 ** ((log2(p.numerator) - log2(p.denominator) - i * log2(n)) / (i * d) - 1)
        )
        candidates.append((u, i, p))
    u, i, p = min(candidates)
    assert p <= n**i * (2 * u) ** (d * i)
    return u


def verify():
    cases = {}
    for a, group in enumerate(ROWS):
        for t in group:
            assert any(
                (16768 + 11 * g) // 256 == (16778 + 11 * g) // 256 == t
                for g in range(1024)
            )
        blocks = [(28 + 8 * a + z) % 64 for z in range(8)]
        parts = [blocks] if a != 4 else [blocks[:4], blocks[4:]]
        for part in parts:
            for r in range(3):
                ks = [k for k in part if k % 3 == r]
                assert ks == list(range(ks[0], ks[0] + 3 * len(ks), 3))
                for t in group:
                    assert (
                        len(
                            {
                                (15808 + 128 * t + z) // 1024
                                for z in range(128)
                                if (15808 + 128 * t + z) % 1024 // 16 in ks
                            }
                        )
                        == 1
                    )
                for row in range(12):
                    if (64 * row + r) % 3:
                        continue
                    cs = [(64 * row + k) // 3 for k in ks]
                    first, last = cs[0], cs[-1]
                    good = sum(
                        0
                        <= (b * 256 + first - 16768) // 11
                        == (b * 256 + last - 16768) // 11
                        < 1024
                        for b in range(65, 110)
                    )
                    assert good == 48 - 4 * len(ks)
                key = len(group), len(ks)
                cases[key] = cases.get(key, 0) + 1
    assert sum(cases.values()) == 27
    sums = [0, 0, 0]
    for (late, width), n in sorted(cases.items()):
        u = [cap(d, late, width, 48 - 4 * width) for d in DEGREES]
        print(late, width, n, u)
        sums = [s + x**d * n * width for s, x, d in zip(sums, u, DEGREES)]
    z = [ceil((v / 64) ** (1 / d)) for v, d in zip(sums, DEGREES)]
    assert all(x**d * 64 >= v for x, v, d in zip(z, sums, DEGREES))
    assert all(x <= limit for x, limit in zip(z, (1325, 1789, 2805), strict=True))
    print(z)


if __name__ == "__main__":
    verify()
