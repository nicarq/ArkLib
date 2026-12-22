from fractions import Fraction as Q
from itertools import product
from functools import cache
from math import comb, ceil, factorial
from pathlib import Path
import angles as v
from angles import PPM, R, C, up, exp_minus

if not __debug__:
    raise RuntimeError("Assertions required")

PAIRS = (
    (8250, 15000, 650, 71),
    (15000, 24000, 700, 71),
    (24000, 38000, 770, 83),
    (38000, 54000, 820, 115),
    (54000, 80000, 630, 115),
    (80000, 430250, 425, 115),
)
SINGLE = (0, 6000, 12000, 20000, 50000, 430250)
DELTA = Q(3, 80)


def rows(path):
    return [tuple(map(int, x.split())) for x in Path(path).read_text().splitlines()]


def supports():
    parts = []
    rank = 2**98
    for k in range(31, 0, -1):
        if rank == 0:
            break
        n = max(i for i in range(k, 129) if comb(i, k) <= rank)
        parts.append((n, k))
        rank -= comb(n, k)
    assert rank == 0 and [n for n, k in parts[:3]] == [126, 122, 121]
    assert Q(comb(126, 31), 2**98) <= Q(882, 1000)
    for s, w in enumerate([245] * 121 + [230] * 2 + [200] * 3 + [118, 0]):
        mass = 0
        forced = set()
        for n, k in parts:
            if s < n:
                mass += comb(n - 1, k - 1)
            elif s in forced:
                mass += comb(n, k)
            forced.add(n)
        assert Q(mass, 2**98) <= Q(246, 1000) * min(1, Q(1082 * w, 245000))

    def over_exp(x):
        if x <= 0:
            return Q(exp_minus(-x.numerator, x.denominator)[1], R)
        return Q(R, exp_minus(x.numerator, x.denominator)[0])

    for t in sorted({0, 121} | {121 - n for n, k in parts if n < 121}):
        for x, y, z in product([0, 1], [0, 1], [0, 3]):
            cost = Q(0)
            for n, k in parts:
                free = (
                    max(0, t - max(0, 121 - n)) + (n >= 122) * x + (n == 126) * (y + z)
                )
                exponent = (
                    Q(245 * t + 230 * (x + y) + 200 * z, 1000)
                    - Q(k * free, n)
                    - (n < 122) * y
                )
                cost += comb(n, k) * over_exp(exponent)
            assert cost <= 2**98

    def poly(n, k, h):
        return sum(
            (-1) ** r * comb(h, r) * comb(n - h, k - r) for r in range(min(k, h) + 1)
        )

    @cache
    def tail(i, h):
        if i == len(parts):
            return 0, 0
        n, k = parts[i]
        width = parts[i - 1][0]
        scores = []
        for j in range(max(0, h + n - width), min(n, h) + 1):
            leading = poly(n, k, j)
            for bit in [0, 1]:
                if not 0 <= h - j - bit < width - n:
                    continue
                scores.extend(
                    leading + (1 - 2 * bit) * value for value in tail(i + 1, j)
                )
        return min(scores), max(scores)

    for h, bit in product(range(64), range(2)):
        peak = max(
            abs(poly(126, 31, h) + (1 - 2 * bit) * score) for score in tail(1, h)
        )
        assert peak <= 2**98 * Q(617, 1000) ** h * Q(763, 1000) ** bit
    assert 383 * 118 < 237 * 245
    assert Q(383, 2000) * 252 > 45 and Q(13 * 126, 2000) > Q(8, 10)
    assert sum(Q(45**j, factorial(j)) for j in range(50)) > 10**18
    assert 1 + Q(8, 10) + Q(8, 10) ** 2 / 2 > 2
    assert (1 + Q(1, 10**18)) ** 30 <= 1 + Q(1, 10**12)
    print("weighted nonnegative factors and signed colex bounds checked")


def rotations():
    charges = [15, 15, 45, 45, 45, 127, 245]
    for a in range(4):
        total = sum((2 - ((a + i) % 4 == 0)) * w for i, w in enumerate(charges))
        assert Q(total, 245 * 112) <= DELTA
    assert 30 * 512 * sum(charges) <= 33668 * 245
    assert 30 * 256 * (245 + 127) <= 11662 * 245
    assert 2 * 14336 * 1400 <= 185000 * (256 - 8)
    print(
        "rotation loss fraction",
        DELTA,
        "absolute bound",
        ceil(Q(30 * 512 * sum(charges), 245)),
    )


def pack(mode, scalar):
    k, l, a, b, d = mode
    assert k >= l >= 0 and a > 0 and a <= 1400 and (l == 0 or not scalar)
    if k + l <= 4:
        assert (k, l, a, b) in v.MODES[:8] and d == 0
        return
    assert b == 0
    assert d == 0 or (d == 11662 and l == 0 and not scalar)
    for sign in [-1, 1]:

        def loss(x):
            return 185000 * (R - sign * C[x % 256] - (x % 64 != 0))

        q = {}
        for x, y in product(range(-16, 17), repeat=2):
            first = loss(k * x + l * y)
            second = loss(k * y - l * x)
            fee = a * (x * x + y * y) * R
            reduced = min(first, second)
            if scalar:
                reduced = min(first - a * x * x * R, second - a * y * y * R)
            if d:
                reduced -= fee
            full = first + second - fee
            q[x, y] = (
                (full, reduced) if scalar or d else (2 * full, min(full, 2 * reduced))
            )
        digits = range(-8, 9)
        simple = [
            min(q[x, y][j] for x, y in product(digits, repeat=2)) for j in range(2)
        ]
        diagonal = [
            min(q[x + y, y - x][j] for x, y in product(digits, repeat=2))
            for j in range(2)
        ]
        full = removed = 10**40
        for x, y, s, t in product(digits, repeat=4):
            f, g = q[x + y, t - s]
            h, j = q[s + t, y - x]
            full = min(full, f + h)
            removed = min(removed, g + h, f + j)
        standard = simple[0] + diagonal[0] + full
        partial = min(
            simple[1] + diagonal[0] + full,
            simple[0] + diagonal[1] + full,
            simple[0] + diagonal[0] + removed,
        )
        assert standard >= 0 and partial >= (-256 * a * R if d else 0), (
            mode,
            scalar,
            sign,
            standard,
            partial,
        )


def small(t):
    v0 = Q(246, 1000) * 8250
    best = 1 + v0 / 64
    moments = [Q(1)]
    for m in range(1, 7):
        moments.append(
            v0
            * sum(
                comb(2 * m - 1, 2 * j - 1) * 512 ** (j - 1) * moments[m - j]
                for j in range(1, m + 1)
            )
        )
        gain = max(
            Q(
                x * x + y * y - t,
                (max(16 * x - 8, 0) ** 2 + max(16 * y - 8, 0) ** 2) ** m,
            )
            for x, y in product(range(9), repeat=2)
            if x * x + y * y > t
        )
        best = min(best, gain * 4**m * moments[m] / comb(2 * m, m))
    return ceil(best * PPM)


@cache
def powers(rate, delta):
    x, y = exp_minus(rate * delta, 1000 * PPM)
    a = b = R
    answer = []
    for i in range(0, 430251, delta):
        answer.append((a, b))
        a, b = a * x // R, up(b * y, R)
    return answer


def intervals(mode, u, ratio, delta, scalar):
    k, l, a, b, d = mode
    i = u // delta
    p = powers(1000 * a, delta)
    if d:
        hi = p[max(0, (u - d) // delta)][1]
    else:
        hi = up(p[i][1] + powers((1000 - ratio) * a, delta)[i][1], 2)
    if k + l >= 5:
        hi = up((10**12 + 1) * hi, 10**12)
        if not scalar and not d:
            assert hi <= R
        hi = min(R, hi)
        lo = -hi
    elif b:
        lo = powers((1082 if scalar else 1000) * b, delta)[i + 1][0]
    else:
        lo = 0
    assert lo <= hi
    return lo, hi


def sites(modes, solo):
    for x in range(129):
        assert v.carried(x) >= v.carried(-x)
        for y in [x] if solo else range(x + 1):
            basis = tuple(v.wave(k, l, x, y) for k, l, a, b, d in modes)
            yield v.carried(x) + v.carried(y), v.carried(-x) + v.carried(-y), basis


def bound(t, weights, grid, bands):
    cap = max(
        (max(0, x - t) + max(0, y - t)) * R * PPM // 2
        - sum(c * (l if c >= 0 else h) for c, (l, h) in zip(weights, basis))
        for x, y, basis in grid
    )
    return [
        up(
            cap
            + max(
                sum(c * (h if c >= 0 else l) for c, (l, h) in zip(weights, line))
                for line in band
            ),
            R,
        )
        for band in bands
    ]


def scalar_caps(modes):
    out = [0] * 32
    grid = list(sites(modes, True))
    for lo, hi in zip(SINGLE, SINGLE[1:]):
        bands = [
            [
                tuple(intervals(m, u, 0, 50, True) for m in modes)
                for u in range(lo, hi, 50)
            ]
        ]
        data = rows(f"uni-{lo}.txt")
        assert len(data) == 32
        for j, (t, *weights) in enumerate(data):
            assert t == 4 * j and len(weights) == len(modes)
            out[j] = max(out[j], bound(t, weights, grid, bands)[0])
    print("scalar caps", *out)
    return out


def verify():
    v.layers()
    v.rates()
    supports()
    rotations()
    solo = rows("uni.txt")
    modes = rows("pair.txt")
    assert len(modes) == 115
    for j, listing in enumerate((modes, solo)):
        for item in listing:
            pack(item, bool(j))
        print("packed rates checked", len(listing), "scalar" if j else "pair")
    caps = scalar_caps(solo)
    grid = list(sites(modes, False))
    result = [[small(i * 4)] for i in range(32)]
    for lo, hi, r, count in PAIRS:
        data = rows(f"pair-{lo}.txt")
        assert len(data) == len(result)
        bands = [
            [
                tuple(intervals(m, u, d, 250, False) for m in modes[:count])
                for u in range(lo, hi, 250)
            ]
            for d in [0, r]
        ]
        p = DELTA * 1000 / r
        assert 0 < p <= 1 and r <= 1000
        for j, (t, *weights) in enumerate(data):
            assert t == 4 * j and len(weights) == count
            h0, h1 = bound(t, weights, grid, bands)
            if lo * r < 33668 * 1000:
                h1 = max(h1, caps[j])
            assert h0 <= h1
            result[j].append(min(caps[j], ceil(h0 + (h1 - h0) * p)))
        print("energy range checked", lo, hi)
    for j, vals in enumerate(result):
        print(j * 4, *vals, max(vals))
    return [max(vals) for vals in result]


if __name__ == "__main__":
    calculated = verify()
    saved = list(map(int, Path("hinges.txt").read_text().split()))
    assert calculated == saved
    print("all 32 saved bounds reproduced")
