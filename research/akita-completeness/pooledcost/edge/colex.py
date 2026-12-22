from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, prod

SIZE = 2**98
CUT = 114
MU = F(99317, 100000)
C = F(5, 258048)
SCALE = C * 7168


def decompose():
    rank = SIZE
    top = 128
    fixed = ()
    for k in range(31, 0, -1):
        if not rank:
            break
        n = max(i for i in range(k, top) if comb(i, k) <= rank)
        yield n, k, fixed
        rank -= comb(n, k)
        top = n
        fixed += (n,)
    assert rank == 0


LAYERS = tuple(decompose())


@cache
def included(indices):
    assert len(set(indices)) == len(indices)
    total = 0
    for n, k, fixed in LAYERS:
        outside = [i for i in indices if i >= n]
        if all(i in fixed for i in outside):
            d = len(indices) - len(outside)
            if d <= k:
                total += comb(n - d, k - d)
    return total


@cache
def largest(d):
    return F(included(tuple(range(d))), SIZE)


@cache
def profile(d):
    den = included(tuple(range(d)))
    x = [F(1)] * CUT + [
        F(included(tuple(range(d - 1)) + (i,)), den) for i in range(CUT, 128)
    ]
    assert all(0 <= v <= 1 for v in x)
    assert all(sum(v * v for v in x[r::4]) <= 32 * MU for r in range(4))
    eps = F(0)
    price = defaultdict(F)
    for k in range(d + 1):
        a = d - k
        for high in combinations(range(CUT, 128), k):
            y = prod(x[i] for i in high)
            lo = F(included(tuple(range(CUT - a, CUT)) + high), den)
            hi = F(included(tuple(range(a)) + high), den)
            assert 0 <= lo <= hi <= 1
            need = max(y - lo, hi - y)
            if k <= 1:
                eps = max(eps, need)
            else:
                amount = need - eps - sum(price[p] for p in combinations(high, 2))
                if amount > 0:
                    for p in combinations(high, 2):
                        price[p] += amount / comb(k, 2)
            assert need <= eps + sum(price[p] for p in combinations(high, 2))
    return tuple(x), eps, dict(price)


@cache
def pair_price(d, equal_residue):
    prices = profile(d)[2]
    total = defaultdict(F)
    for (i, j), v in prices.items():
        total[(i % 4, j % 4)] += v
        total[(j % 4, i % 4)] += v
    return max(
        total[r, s] for r in range(4) for s in range(4) if (r == s) == equal_residue
    )


@cache
def merge_price(q, d, m):
    x, y = profile(q)[0], profile(d)[0]
    return max(
        sum(abs(y[i] - x[i] ** m) for i in range(r, 128, 4)) / 32 for r in range(4)
    )


def histogram(residues):
    counts = [0] * 32
    for n, k, fixed in LAYERS:
        count = sum(i % 4 in residues for i in range(n))
        forced = sum(i % 4 in residues for i in fixed)
        for j in range(k + 1):
            counts[forced + j] += comb(count, j) * comb(n - count, k - j)
    assert sum(counts) == SIZE
    return counts


def centered(residues):
    counts = histogram(residues)
    avg = F(sum(i * m for i, m in enumerate(counts)), SIZE)
    return tuple(
        sum(m * (i - avg) ** k for i, m in enumerate(counts)) / SIZE for k in range(7)
    )


def two_blocks(v, w):
    return 15 * (v[2] * w[4] + w[2] * v[4]) + 20 * v[3] * w[3]


def diagonal():
    assert SCALE == F(5, 36)
    masks = [
        tuple(i for i in range(4) if bits[i]) for bits in product((0, 1), repeat=4)
    ]
    moments = [centered(r) for r in masks]
    v = centered((1, 3))
    assert all(v[p] == max(z[p] for z in moments) for p in (2, 4, 6))
    assert max(two_blocks(x, y) for x, y in product(moments, repeat=2)) == two_blocks(
        v, v
    )
    print("Conditional diagonal norms for the packing box")
    for n in (17, 18, 19, 30):
        t2 = n * v[2]
        t4 = n * v[4] + 6 * comb(n, 2) * v[2] ** 2
        t6 = n * v[6] + comb(n, 2) * two_blocks(v, v) + 90 * comb(n, 3) * v[2] ** 3
        print(
            n,
            *(
                f"{float(SCALE) * float(t) ** (1 / d):.10f}"
                for t, d in zip((t2, t4, t6), (2, 4, 6))
            ),
        )
    assert SCALE**2 * t2 < F("1.84961") ** 2
    assert SCALE**4 * t4 < F("2.43396") ** 4
    assert F("2.9040265") ** 6 < SCALE**6 * t6 < F("2.9040266") ** 6


if __name__ == "__main__":
    assert len(LAYERS) == 30
    assert included(()) == SIZE
    print("d, normalized inclusion cap, eps, same-residue and other pair prices")
    for d in range(1, 7):
        print(
            d,
            *(
                f"{float(x):.10f}"
                for x in (
                    largest(d) * 4**d,
                    profile(d)[1],
                    pair_price(d, True),
                    pair_price(d, False),
                )
            ),
        )
    diagonal()
