from fractions import Fraction as Q
from itertools import product, pairwise
from math import factorial, comb, ceil
from pathlib import Path
import dyadic as c
from dyadic import SCALE as S, M, cos, exponential

if not __debug__:
    raise RuntimeError("Assertions required")


def supports():
    blocks = {}
    left = 2**98
    k = 31
    for n in range(127, 0, -1):
        if 0 < comb(n, k) <= left:
            blocks[n] = k
            left -= comb(n, k)
            k -= 1
    assert left == 0 and max(blocks) == 126 and blocks[122] == 30
    for h in range(1, 7):
        mass = sum(comb(n - h, k - h) for n, k in blocks.items() if k >= h)
        assert mass * 1000**h <= 2**98 * 246**h
    level = [(0, 0)]
    for n in range(127):
        if n in blocks:
            k = blocks[n]
            coeff = [comb(n, k)]
            for j in range(n):
                b = (n - 2 * k) * coeff[j] - j * coeff[j - 1]
                assert b % (n - j) == 0
                coeff.append(b // (n - j))
        nxt = [[] for _ in range(n + 2)]
        for j, span in enumerate(level):
            for b in [0, 1]:
                for fee in span:
                    value = coeff[j] + (1 - 2 * b) * fee if n in blocks else fee
                    if n == 126:
                        h = min(j, 126 - j)
                        rare = b if j <= 63 else 1 - b
                        assert (
                            abs(value) * 1000 ** (h + rare)
                            <= 2**98 * 617**h * 763**rare
                        )
                    nxt[j + b].append(value)
        level = [(min(s), max(s)) for s in nxt]
    r = Q(118, 245)
    assert Q(237, 2000) >= r * Q(383, 2000)
    length = 126 + r
    for y in [0, length]:
        first = exponential(Q(13, 2000) * y)[1]
        second = exponential(Q(383, 2000) * (2 * length - y) - Q(185, 1000) * y)[1]
        assert Q(first + second, S) ** 30 <= 1 + Q(1, 10**12)

    def e(x):
        if x > 0:
            return Q(S, exponential(x)[0])
        return Q(exponential(-x)[1], S)

    for u, b, d, z in product(range(122), range(2), range(2), (0, 3)):
        total = 0
        for n, k in blocks.items():
            sites = max(0, u - 121 + n) if n <= 121 else u + b + (d + z) * (n == 126)
            base = Q(245 * u + 230 * (b + d) + 200 * z, 1000)
            total += comb(n, k) * e(base - Q(k * sites, n) - d * (n < 122))
        assert total <= 2**98
    assert 1000 * comb(126, 31) < 882 * 2**98
    weights = [245] * 121 + [230, 230, 200, 200, 200, 118, 0]
    for j, v in enumerate(weights):
        count = sum(
            comb(n - 1, k - 1) if n > j else comb(n, k) if n < j and j in blocks else 0
            for n, k in blocks.items()
        )
        assert count * 1000 <= 246 * 2**98
        assert count * 245 * 10**6 <= 1082 * v * 246 * 2**98
    for i in range(128):
        loss = sum((245 - v) * (2 - ((i + j) % 4 == 0)) for j, v in enumerate(weights))
        assert Q(loss, 245 * 112) <= Q(3, 80)
    assert sum(245 - v for v in weights) * 512 * 30 <= 33668 * 245
    assert (245 + 127) * 256 * 30 <= 11662 * 245
    assert (256 - 4 * (245 + 127) / Q(245)) * 185000 > 2 * 1400 * 14336
    print("bit recursion, all minority counts and weighted colex bounds checked")


def read(path):
    return [
        list(map(int, s.split())) for s in Path(path).read_text().strip().splitlines()
    ]


def verify_modes(modes, single):
    base = c.steps()[:8]
    for k, l, a, b, d in modes:
        assert k >= l >= 0 and 0 < a <= 1400 and not (single and l != 0)
        if k + l <= 4:
            assert (k, l, a, b) in base and d == 0
            continue
        assert not b and (d == 0 or d == 11662 and l == 0 and not single)
        for sign in [1, -1]:
            indices = range(-16, 17)

            def charge(x):
                return 185000 * (S - sign * cos(x) - (8 if x % 64 else 0))

            def fees(x, y):
                a1 = charge(k * x - l * y)
                a2 = charge(k * y + l * x)
                fee = a * S * (x * x + y * y)
                loss = min(a1, a2)
                if d:
                    loss -= fee
                if single:
                    loss = min(a1 - a * S * x * x, a2 - a * S * y * y)
                uncut = a1 + a2 - fee
                return uncut, loss, uncut // 2

            q = {(x, y): fees(x, y) for x, y in product(indices, repeat=2)}

            def choose(x, y, i):
                r = 16 - abs(y)
                return min(q[x, z][i] for z in range(-r, r + 1, 2))

            def sector(u, v, w):
                one = min(z[u] for (x, y), z in q.items() if max(abs(x), abs(y)) <= 8)
                two = min(choose(x, x, v) for x in indices)
                cross = min(
                    choose(x, y, w) + choose(y, x, 0)
                    for x, y in product(indices, repeat=2)
                )
                return one + two + cross

            assert sector(0, 0, 0) >= 0
            assert min(sector(1, 0, 0), sector(0, 1, 0), sector(0, 0, 1)) >= (
                -256 * a * S if d else 0
            )
            if not d and not single:
                assert min(sector(2, 0, 0), sector(0, 2, 0), sector(0, 0, 2)) >= 0
    print(len(modes), "modes checked from pairwise parity constraints")


def moments(levels):
    v = Q(8250 * 246, 1000)
    coeff = [v * Q(512 ** (j - 1), factorial(2 * j)) for j in range(1, 7)]
    product_terms = [Q(1)] + [Q(0)] * 6
    sums = [Q(0)] * 7
    for j in range(1, 7):
        product_terms = [
            sum(
                a * b
                for i, a in enumerate(product_terms)
                for l, b in enumerate(coeff, 1)
                if i + l == m
            )
            for m in range(7)
        ]
        sums = [x + y / factorial(j) for x, y in zip(sums, product_terms)]
    for t, budget in enumerate(levels):

        def safe(j):
            bound = factorial(j) ** 2 * 4**j * sums[j]
            return all(
                M * bound * (x * x + y * y - 4 * t)
                <= budget * (max(0, 16 * x - 8) ** 2 + max(0, 16 * y - 8) ** 2) ** j
                for x, y in product(range(9), repeat=2)
            )

        assert M * (1 + v / 64) <= budget or any(safe(m) for m in range(1, 7))
    print("directional moments verified by truncated power series")


def interval(row, energy, p, step):
    k, l, a, b, d = row
    if d:
        high = exponential(Q(a * (energy - d), M))[1]
    else:
        value = Q(a * energy, M)
        high = ceil(Q(exponential(value)[1] + exponential(value * (1 - p))[1], 2))
    if k + l >= 5:
        high = ceil(Q(1000000000001, 10**12) * high)
        if step == 250 and not d:
            assert high <= S
        high = min(S, high)
        return -high, high
    return exponential(
        Q(b * (energy + step), M) * (Q(1082, 1000) if step == 50 else 1)
    )[0] if b else 0, high


def locations(modes, solo):
    if solo:
        for x in range(129):
            digits = [((i + 8) // 16 + 8) % 16 - 8 for i in [x, -x]]
            yield (
                2 * digits[0] ** 2,
                2 * digits[1] ** 2,
                [cos(x * k) for k, l, a, b, d in modes],
            )
    else:
        yield from c.residues([r[:4] for r in modes])


def intercept(coeff, t, points):
    correction = 20 * sum(map(abs, coeff))
    return correction + max(
        (max(0, x - t) + max(0, y - t)) * M * S // 2
        - sum(a * b for a, b in zip(coeff, v))
        for x, y, v in points
    )


def cost(coeff, table):
    return max(sum(max(c * l, c * h) for c, (l, h) in zip(coeff, v)) for v in table)


def singles(modes):
    points = list(locations(modes, True))
    caps = [0] * 32
    for left, right in pairwise((0, 6000, 12000, 20000, 50000, 430250)):
        table = [
            [interval(row, u, 0, 50) for row in modes] for u in range(left, right, 50)
        ]
        data = read(f"uni-{left}.txt")
        assert len(data) == 32
        for j, (t, *coeff) in enumerate(data):
            assert t == 4 * j and len(coeff) == len(modes)
            caps[j] = max(caps[j], intercept(coeff, t, points) + cost(coeff, table))
    print("single-site caps verified")
    return caps


def pairs(modes, caps, budgets):
    points = list(locations(modes, False))
    edges = [8250, 15000, 24000, 38000, 54000, 80000, 430250]
    for (left, right), ratio in zip(
        pairwise(edges), [650, 700, 770, 820, 630, 425], strict=True
    ):
        r = Q(ratio, 1000)
        data = read(f"pair-{left}.txt")
        assert len(data) == 32
        length = len(data[0]) - 1
        assert 0 < length <= len(modes)
        band0 = [
            [interval(m, u, 0, 250) for m in modes[:length]]
            for u in range(left, right, 250)
        ]
        band1 = [
            [interval(m, u, r, 250) for m in modes[:length]]
            for u in range(left, right, 250)
        ]
        for j, (t, *coeff) in enumerate(data):
            assert t == 4 * j and len(coeff) == length
            baseline = intercept(coeff, t, points)
            a = baseline + cost(coeff, band0)
            b = baseline + cost(coeff, band1)
            if left * r < 33668:
                b = max(b, caps[j])
            assert a <= b
            total = min(caps[j], a + (b - a) * Q(3, 80) / r)
            assert total <= budgets[j] * S, (left, t, total - budgets[j] * S)
        print("fourier dual checked", left, right)


def main():
    c.directed()
    supports()
    levels = list(map(int, Path("hinges.txt").read_text().split()))
    assert len(levels) == 32
    solo = read("uni.txt")
    modes = read("pair.txt")
    verify_modes(solo, True)
    verify_modes(modes, False)
    moments(levels)
    caps = singles(solo)
    pairs(modes, caps, levels)


if __name__ == "__main__":
    main()
