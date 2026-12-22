from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, comb, isqrt

from hinge import J2, count, exact, grid, rank_bound, responses, slots, windows
from offers import CELLS, COUNTS, source
from weights import band

from reference import half, whole

REF = (1130349, 480483, 485833, 465368, 1262333)
HALF = (
    (1063802, 420846, 68036, 5711, 229),
    (453886, 174727, 28058, 2115, 61),
    (445329, 214148, 41911, 4022, 167),
    (425906, 206790, 40913, 3975, 167),
    (1154429, 469821, 114842, 5384, 100),
)
QUAD = (
    (106426020, 42952731, 9155932, 121755),
    (45369911, 17817508, 3821114, 48802),
    (44488902, 22180111, 6289349, 105253),
    (42569827, 21515452, 6151224, 108089),
    (115153195, 47171832, 12207383, 12622),
)
TARIFF = source(
    "offers.json", "9cc70d36def21a375c2efd5c402611cacd84c173484f0d186e3682249e98623c"
)
BASE = F(sum(i * j for i, j in zip(REF, COUNTS, strict=True)), 512 * 10**6)


def quad(i):
    a, b, c, r = QUAD[i]
    return (F(a - 100 * REF[i], 10**8), F(b, 10**8), F(c, 10**8)), F(r, 10**18)


def scale(k, x):
    return sum(x[j] * k**j * 400 ** (len(x) - 1 - j) for j in range(len(x)))


def controls():
    assert (
        len(whole) == 14337
        and len(half) == 7169
        and sum(whole) == 2**512
        and sum(half) == 2**256
    )
    j2 = [scale(j, J2) for j in range(-4816, 9521)]
    assert F(
        sum(z * n for z, n in zip(j2, whole, strict=True)), 2**512 * 400**12
    ) == sum(c * exact[(j,) if j else ()] for j, c in enumerate(J2))
    for i, t in enumerate(TARIFF):
        assert (
            ceil(F(sum(x * n for x, n in zip(t, whole, strict=True)) * 1000, 2**512))
            == REF[i]
        )
        _, _, c, d, e = HALF[i]
        assert 0 <= 3 * d * d <= 8 * c * e and e > 0
        p = QUAD[i]
        assert p[-1] >= 0
        for k, b in enumerate(t):
            j = k - 4816
            assert scale(j, HALF[i]) >= b * 1000 * 400**4
            assert (
                scale(j, p[:3]) * 10**10 * 400**10 + p[3] * j2[k]
                >= b * 10**15 * 400**12
            )


@cache
def physical(b):
    return tuple(band((3312 + 80 * b + 8 * a) % 512) for a in range(10))


def index(i):
    return 1 if i == 4 else i


@cache
def placements(k):
    b, t, l = k
    if t == "whole":
        return {tuple(sorted(x)) for x in combinations(physical(b), count(b))}
    if t == "half":
        return {(i,) for i in physical(b)}
    assert t == "res"
    n = 10 - count(b) - int(b in responses)
    return {(sorted(x, key=index)[l],) for x in combinations(physical(b), n)}


def layout():
    allslots = Counter()
    for b in range(30):
        for a, i in enumerate(physical(b)):
            assert {band((3312 + 80 * b + 8 * a + j) % 512) for j in range(8)} == {i}
            allslots[i] += 8
    assert [allslots[i] for i in range(5)] == [
        m * n for m, n in zip(CELLS, COUNTS, strict=True)
    ]
    for k in slots:
        assert {tuple(sorted(map(index, x))) for x in placements(k)} == slots[k]
    assert sum(count(b) for b in range(30)) == 132
    assert (
        len(grid) == 31
        and len(windows) == 36
        and sum(5 - count(b) for b in responses) == 22
    )


def combine(a, b):
    return tuple(
        sum(comb(j, k) * a[k] * b[j - k] for k in range(j + 1)) for j in range(7)
    )


@cache
def single(kind, i):
    if kind == "whole":
        table = [t * 1000 - REF[i] for t in TARIFF[i]]
        den = 10**6
        hist = whole
    elif kind == "half":
        table = [
            scale(2 * j - 4816, HALF[i]) - REF[i] * 400**4 for j in range(len(half))
        ]
        den = 10**6 * 400**4
        hist = half
    else:
        assert kind == "res"
        table = [
            scale(j - 4816, QUAD[i][:3]) - 100 * REF[i] * 400**2
            for j in range(len(whole))
        ]
        den = 10**8 * 400**2
        hist = whole
    u = den * 512 * CELLS[i]
    return tuple(
        F(sum(z**j * n for z, n in zip(table, hist, strict=True)), sum(hist) * u**j)
        for j in range(7)
    )


@cache
def moments(kind, p):
    x = (F(1),) + (F(0),) * 6
    for i in p:
        x = combine(x, single(kind, i))
    for _ in range(3):
        x = combine(x, x)
    return x


def total(fn):
    return sum(fn(k) for k in [*grid, *windows]) + sum(
        rank_bound(b, [fn(k) for k in keys]) for b, keys in responses.items()
    )


@cache
def size(k):
    v = max(moments(k[1], p)[2] for p in placements(k))
    return 1 + isqrt(v.numerator * 10**20 // v.denominator)


SUM = total(size)


def weight(k):
    return F(size(k), SUM)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    controls()
    layout()
    assert total(weight) == 1
    print("mean by class in millionths", *REF)
    print("combined reference", BASE)
    print("checked energy levels", sum(map(len, TARIFF)))
    print(
        "groups, windows, responses",
        len(grid),
        len(windows),
        sum(5 - count(b) for b in responses),
    )
    print("weight denominator", SUM)
    print("grid weight", sum(weight(k) for k in grid))
    print("window weight", sum(weight(k) for k in windows))
    print(
        "response weight bound",
        sum(rank_bound(b, [weight(k) for k in keys]) for b, keys in responses.items()),
    )


if __name__ == "__main__":
    main()
