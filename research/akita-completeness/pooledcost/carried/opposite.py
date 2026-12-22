from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import ceil, prod
from pathlib import Path

from guide import LINE, envelope, cv, up
from analytic import C, R


GRID = 10**12
SCALE = 10**7
RATES = ((557, 10000), (806, 19))
PAIRS = [(x, y) for x in range(9) for y in range(x + 1)]
KEYS = PAIRS[1:]
INPUTS = [(a, b) for a in range(9) for b in range(max(-7, -a), a + 1)]
THRESHOLDS = [j * j for j in range(8)]


def profiles():
    angles = {
        (a % 16, b % 16)
        for u, v in INPUTS
        for a, b in ((u, v), (v, -u), (-u, -v), (-v, u))
    }
    assert len(angles) == 256
    weights = [2 - (i % 4 == 0) for i in range(128)]
    assert sum(weights) == 224 and max(weights) == 2 and weights[:64] == weights[64:]
    for (new, _), r, steps in zip(
        RATES,
        [518, 770],
        [[560, 640, 680, 680, 680, 820, 1000], [1000] * 7],
        strict=True,
    ):
        ratio = prod(Q(x, r) for x in steps)
        assert r * (1 + (ratio - 1) / 112) <= new
        print(
            "weight-adjusted rate per thousand",
            new,
            "bound",
            ceil(r * (1 + (ratio - 1) / 112) * 10**6),
        )


def harmonic(x, y, h, k):
    return sum(
        C[16 * ((h * x + sign * k * y) % 16)] + C[16 * ((h * y + sign * k * x) % 16)]
        for sign in (-1, 1)
    )


@cache
def modes():
    return [[harmonic(x, y, h, k) for h, k in KEYS] for x, y in PAIRS]


def intercept(t, prices, ratios):
    peak = None
    for (x, y), freqs in zip(PAIRS, modes(), strict=True):
        hinge = max(0, x * x + y * y - 2 * t) * SCALE
        paid = sum(
            c * (max(0, x * x - v) + max(0, y * y - v))
            for c, v in zip(prices, THRESHOLDS, strict=True)
        )
        offsets = sum(v * f - 4 * abs(v) for v, f in zip(ratios, freqs, strict=True))
        value = 2 * R * (hinge - paid) - offsets
        peak = value if peak is None else max(value, peak)
    return Q(peak, 4 * R)


@cache
def grid(count, pair):
    if not count:
        return (GRID,) * (8 * len(KEYS))
    a, b = pair

    def term(h, k, rate, sign):
        def single(x):
            v = min(R, sign * C[16 * (x % 16)] + 1)
            return (1000 + rate) * R + (1000 - rate) * v

        base = up(GRID * single(h * a + k * b) * single(h * b - k * a), (2000 * R) ** 2)
        assert 0 < base <= GRID
        return up(base**count, GRID ** (count - 1))

    return tuple(
        term(h, p * k, rate, sign)
        for h, k in KEYS
        for rate, _ in RATES
        for sign, p in product((-1, 1), repeat=2)
    )


def parity(pair):
    return sum(x % 2 for x in pair)


def vertices(lo, hi):
    for a in INPUTS:
        j = parity(a)
        if lo <= 64 * j <= hi:
            yield a, a, 0
        for b in INPUTS:
            i = parity(b)
            for t in {lo, hi}:
                if 64 * j < t < 64 * i:
                    n = t - 64 * j
                    for count in {n // (i - j), up(n, i - j)}:
                        yield a, b, count


def bounds(lo, hi):
    seen = set()
    for a, b, count in vertices(lo, hi):
        f = grid(64 - count, a)
        g = grid(count, b)
        pieces = [x * y for x, y in zip(f, g, strict=True)]
        values = tuple(
            up(
                10000 * sum(pieces[i : i + 4]) + 19 * sum(pieces[i + 4 : i + 8]),
                20000 * GRID,
            )
            for i in range(0, len(pieces), 8)
        )
        seen.add(values)
    return sorted(seen)


def checked(table, prices, harmonics, t, rows):
    assert len(table) == len(prices) == 8 and min(prices) >= 0
    assert len(harmonics) == len(KEYS) and 0 < t < 64
    base = intercept(t, prices, harmonics)
    linear = sum(p * v for p, v in zip(prices, table, strict=True))
    used = [(i, abs(k)) for i, k in enumerate(harmonics) if k]
    mixed = max(sum(v * row[i] for i, v in used) for row in rows)
    price = (224 * (base + Q(mixed, GRID)) + linear) / SCALE
    assert price >= 0
    return ceil(price * LINE)


def records():
    out = {}
    for line in Path(__file__).with_name("angles.txt").read_text().splitlines():
        start, t, *coeffs = map(int, line.split())
        assert start in range(0, 129, 8)
        out.setdefault(start, []).append((t, coeffs[:8], coeffs[8:]))
    return out


def evaluate():
    profiles()
    scalar = cv.curves()
    data = records()
    output = []
    for lo in range(0, 129, 8):
        hi = min(128, lo + 7)
        old = [max(r[lo : hi + 1]) for r in scalar]
        best = {t: ceil(x * LINE) for t, x in zip([*THRESHOLDS, 64], old, strict=True)}
        rows = bounds(lo, hi)
        for t, prices, harmonics in data.get(lo, []):
            val = checked(old[:8], prices, harmonics, t, rows)
            best[t] = min(val, best.get(t, val))
        assert best[64] == 0
        envelope([(224 * t, x) for t, x in sorted(best.items())])
        print(lo, hi, len(rows), len(data.get(lo, [])), ceil(old[7] * LINE), best[49])
        output.append([lo, hi + 1, sorted(best.items())])
    return output


if __name__ == "__main__":
    import json

    assert __debug__
    output = evaluate()
    Path("opposite.json").write_text(json.dumps(output) + "\n")
