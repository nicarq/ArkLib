import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random


def prices(log):
    bounds = {}
    for line in Path(log).read_text().splitlines():
        d, tuples, mass, high, ordinary, lifts, rejected = map(int, line.split())
        assert mass == 256 ** (d - 1) and high == 128 ** (d - 1)
        assert tuples == comb(128 + d - 1, d - 1)
        p = F(ordinary, 65536 * mass)
        bounds[d] = F(2**32, 2**32 - 99) ** (d + 1) * (
            F(99 * (d + 1), 16**6)
            + F(rejected, high * 65536)
            + F(lifts, high * 65536) * p**3
        )
    assert 2 * (15 * 128) ** 2 < 2**32 - 99
    L = 2 * sum(comb(2048, 2 * i) for i in range(1, 4))
    assert L < 2**58
    print("cyclic choices", L)
    for d, n, count, bits in [
        (6, 840, 42 * L**2, 104),
        (7, 1629, 7 * L, 104),
        (6, 1024, 7 * L, 128),
        (7, 2048, 7 + 84, 132),
    ]:
        power = count * bounds[d] ** n
        assert power * 2 ** (bits * 2**d) < 1
        assert power * 2 ** ((bits + 1) * 2**d) >= 1
        print(
            "order",
            d,
            "words",
            n,
            "count bits",
            (count - 1).bit_length(),
            "mean bits",
            bits,
        )
    for b8, bits in [(F(3147954053, 10**12), 99), (F(38, 10000), 96), (F(4, 1000), 95)]:
        power = 7 * L * b8**3072
        assert power * 2 ** (bits * 256) < 1
        assert power * 2 ** ((bits + 1) * 256) > 1
        print("conditional B8 <=", b8, "mean bits", bits)


def matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    x, *rest = vertices
    yield from matchings(rest)
    for i, y in enumerate(rest):
        for m in matchings(rest[:i] + rest[i + 1 :]):
            yield m | {(x, y)}


def graphs():
    for k, e in [(6, 2), (7, 1), (7, 2)]:
        counts = Counter()
        for plus, minus in product(matchings(list(range(k))), repeat=2):
            if plus & minus:
                continue
            edges = plus | minus
            pairs = k + e - 7
            if any(
                len(set().union(*m)) == 2 * pairs for m in combinations(edges, pairs)
            ):
                assert k - 2 * pairs > e
                counts["mixed"] += 1
            else:
                assert len(set().union(*edges)) <= (3 if pairs == 2 else 0)
                assert k - len(set().union(*edges)) >= 2 + e
                counts["isolated"] += 1
        print("graph", k, e, dict(counts))


def rank(rows, prime=5):
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            c = row[i] % prime
            if c:
                if i not in pivots:
                    x = pow(c, -1, prime)
                    pivots[i] = tuple(x * z % prime for z in row)
                    break
                row = tuple((x - c * y) % prime for x, y in zip(row, pivots[i]))
    return len(pivots)


def rotations(a, sign, prime=5):
    rows = []
    for _ in a:
        rows.append(a)
        a = (a[-1] * sign % prime,) + a[:-1]
    return rows


def column(values, flip):
    a, c = values
    return [tuple(x + y) for x, y in zip(rotations(a, flip), rotations(c, flip))]


def whole_columns(plus, minus):
    left = column(plus, 2)
    right = column(minus, -2)
    return [tuple((x + y) % 5 for x, y in zip(a, b)) for a, b in zip(left, right)] + [
        tuple(2 * (x - y) % 5 for x, y in zip(a, b)) for a, b in zip(left, right)
    ]


def smooth_controls(rng):
    p = 5
    grid = list(product(range(p), repeat=2))

    def function():
        return [rng.choice([-1, 1]) for _ in range(p)]

    def diff(f, step):
        return [v * f[(i + step) % p] for i, v in enumerate(f)]

    total = 0
    while total < 1000:
        f, g = function(), function()
        a, b = rng.choice(grid)
        if not (a or b):
            continue
        kernel = [(x, y) for x, y in grid if (a * x + b * y) % p == 0]
        derivative = 0
        grouped = 0
        for u, v in grid:
            df, dg = diff(f, u), diff(g, v)
            cells = Counter()
            for x, y in grid:
                cells[(a * x + b * y) % p] += df[x] * dg[y]
            grouped += sum(t * t for t in cells.values())
            derivative += sum(sum(diff(df, x)) * sum(diff(dg, y)) for x, y in kernel)
        assert grouped == derivative
        for t in [f] * int(b != 0) + [g] * int(a != 0):
            single = sum(sum(diff(diff(t, u), v)) for u, v in grid)
            assert 0 <= derivative <= single * p**2
        total += 1
    print("smooth and drop", total)


def elimination(rows, width, prime=5):
    reduced = []
    pivots = []
    remaining = list(rows)
    for j in range(width):
        idx = next((i for i, row in enumerate(remaining) if row[j] % prime), None)
        if idx is None:
            continue
        v = remaining.pop(idx)
        inv = pow(v[j], -1, prime)
        pivot = tuple(x * inv % prime for x in v)

        def clear(rows, j=j, pivot=pivot):
            return [
                tuple((x - y * r[j]) % prime for x, y in zip(r, pivot)) for r in rows
            ]

        reduced = clear(reduced) + [pivot]
        remaining = clear(remaining)
        pivots.append(j)
    kernel = []
    for j in range(width):
        if j in pivots:
            continue
        z = [0] * width
        z[j] = 1
        for i, v in zip(pivots, reduced):
            z[i] = (-v[j]) % prime
        kernel.append(tuple(z))
    return pivots, kernel


def runs(pivots, length):
    return sum((j + 1) % length not in pivots for j in pivots)


def verify_projection(W, length):
    shifted = [(-r[-1] % 5,) + r[:-1] for r in W]
    d = rank(W)
    loss = rank(W + shifted) - d
    pivots, _ = elimination(W, length)
    assert loss <= 2 and len(pivots) == d
    assert rank([[row[j] for j in pivots] for row in W]) == d
    blocks = runs(pivots, length)
    assert blocks <= loss + 1
    return blocks


def verify_rank_four(n, rng):
    grid = list(product(range(5), repeat=n))

    def pair():
        return (rng.choice(grid), rng.choice(grid))

    counts = Counter()
    m = 2 * n
    for i in range(1800):
        p, r = pair(), pair()
        if i % 3 == 0:
            r = p
        if i % 7 == 0:
            p = (grid[0], grid[0])
        A = whole_columns(p, r)
        B = whole_columns(pair(), pair())
        _, kernel_A = elimination(zip(*A), m)
        _, kernel_all = elimination(zip(*(A + B)), m * 2)
        for k in (kernel_A, [r[m:] for r in kernel_all]):
            counts[verify_projection(k, m)] += 1
        assert rank([r[m:] for r in kernel_all]) == m - rank(A + B) + rank(A)
    print("rank four degree", n, "cyclic runs", dict(counts))


def mul(a, b, sign):
    cols = rotations(a, sign)
    return tuple(sum(x * y for x, y in zip(r, b)) % 5 for r in zip(*cols))


def verify_rank_three(n, rng):
    grid = list(product(range(5), repeat=n))

    def slopes():
        if n == 2:
            yield from product(grid[1:], grid[1:], [(1, 0), (0, 1), (1, 2), (2, 4)])
        else:
            for _ in range(3000):
                yield tuple(rng.choice(grid[1:]) for _ in range(3))

    counts = Counter()
    for a, b, c in slopes():
        W = []
        for i in range(n):
            z = tuple(int(i == j) for j in range(n))
            first = mul(a, z, -2)
            second = mul(c, mul(b, z, -2), 2)
            x = tuple((-x - y) % 5 for x, y in zip(first, second))
            W.append(
                tuple(3 * (x + y) % 5 for x, y in zip(x, z))
                + tuple((y - x) % 5 for x, y in zip(x, z))
            )
        assert rank(W) == n
        counts[verify_projection(W, 2 * n)] += 1
    print("rank three degree", n, "cyclic runs", dict(counts))


def two_blocks(rng):
    p = 5
    for _ in range(500):
        f, g = [[rng.choice([-1, 1]) for _ in range(p)] for _ in range(2)]

        def twice(f, u, v):
            return sum(
                f[x] * f[(x + u) % p] * f[(x + v) % p] * f[(x + u + v) % p]
                for x in range(p)
            )

        def moments(f):
            return [sum(twice(f, u, h) ** 2 for h in range(p)) for u in range(p)]

        M, N = moments(f), moments(g)
        for a, b in [(0, 1), (1, 0), (1, 1), (1, 2)]:
            cube = sum(
                twice(f, a * t, h) * twice(g, b * t, 2 * h)
                for t, h in product(range(p), repeat=2)
            )
            conditional = sum(M[a * t % p] * N[b * t % p] for t in range(p))
            assert 0 <= cube and cube**2 <= p * conditional
            if a and b:
                assert cube**2 <= sum(M) * sum(N)
            if a:
                assert conditional <= sum(M) * p**3
            if b:
                assert conditional <= sum(N) * p**3
    print("two blocks", 2000)


def coset_controls(rng):
    p = 5
    grid = list(product(range(p), repeat=2))
    compatible = 0
    count = 0
    for _ in range(200):
        f, g = [{x: rng.choice([-1, 1]) for x in grid} for _ in range(2)]

        def differentiated(f, direction, h):
            return {
                x: f[x] * f[tuple((a + h * b) % p for a, b in zip(x, direction))]
                for x in grid
            }

        for r in range(1, p):
            direction_f = (1, 2)
            direction_g = (1, r)
            a, b, c = (rng.randrange(p) for _ in range(3))
            assert direction_g[0] * direction_g[1]

            def A(x, a=a):
                return (a * x[0] + x[1]) % p

            def B(y, b=b):
                return (b * y[0] + y[1]) % p

            if (A(direction_f) - B(direction_g)) % p == 0:
                compatible += 1
            image = [(x, y) for x in grid for y in grid if (A(x) - B(y) - c) % p == 0]
            left = right_f = right_g = 0
            for h in range(p):
                df = differentiated(f, direction_f, h)
                dg = differentiated(g, direction_g, h)
                left += abs(sum(df[x] * dg[y] for x, y in image))
                right_f += sum(
                    sum(df[x] for x in grid if A(x) == i) ** 2 for i in range(p)
                )
                right_g += sum(
                    sum(dg[y] for y in grid if B(y) == i) ** 2 for i in range(p)
                )
            assert left**2 <= right_f * right_g
            count += 1
    assert 0 < compatible < count
    print("coset checks", count, "compatible", compatible)


if __name__ == "__main__":
    rng = Random(20261220)
    prices(sys.argv[1])
    graphs()
    for n in (2, 4):
        verify_rank_four(n, rng)
        verify_rank_three(n, rng)
    smooth_controls(rng)
    two_blocks(rng)
    coset_controls(rng)
