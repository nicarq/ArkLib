import sys
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "lowcost"), str(ROOT / "digits")]
from singlelow import Q, bias
from spectrum import GRID, cos

UNIT = 10**14
DIGITS = range(-8, 8)
FIELD = F(2**32, Q) ** 128


def up(x, y):
    return -(-x // y)


@cache
def powers(k, n):
    def upper(x):
        a, b = cos(2 * k * x)
        return up(max(-a, b) ** n * UNIT, GRID**n)

    values = {x: upper(x) for x in range(-16, 17)}
    single = up(sum(values[t] for t in DIGITS), 16)
    plus = up(sum(values[x + y] for x in DIGITS for y in DIGITS), 256)
    minus = up(sum(values[y - x] for x in DIGITS for y in DIGITS), 256)
    joint = up(
        sum(values[x + y] * values[y - x] for x in DIGITS for y in DIGITS),
        UNIT * 256,
    )
    return single, plus, minus, joint


def fourier_mass():
    for cells in (
        [(x,) for x in DIGITS],
        [(x + y,) for x in DIGITS for y in DIGITS],
        [(y - x,) for x in DIGITS for y in DIGITS],
    ):
        intervals = []
        for (x,) in cells:
            a, b = cos(2 * x)
            assert a > 0
            intervals.append((a**16, b**16))
        scale = GRID**16
        n = len(cells)
        mean = F(sum(a for a, _ in intervals), n * scale)
        moment = F(sum(b**2 for _, b in intervals), n * scale**2)
        assert (n - 1) * (moment - mean**2) < 9


def multiply(row, a, b, d):
    result = [row[0]]
    for t in range(1, len(row)):
        result.append(
            row[t] + row[t - 1] * (a + b) + (row[t - 2] * d * UNIT if t > 1 else 0)
        )
    return result


@cache
def full_supports(k):
    a, b, c, d = powers(k, 12)
    row = [1] + [0] * 31
    for _ in range(32):
        row = multiply(row, a, 0, 0)
    for _ in range(48):
        row = multiply(row, b, c, d)
    return F(row[31], UNIT**31 * 2**98)


def packed_sites():
    singles = list(range(16)) + list(range(64, 80))
    pairs = [
        (i + 16 * j, i + 64 + 16 * (4 - j)) for i in range(16) for j in range(1, 4)
    ]
    assert sorted(singles + [i for pair in pairs for i in pair]) == list(range(128))
    return [(j,) for j in singles] + pairs


def layers():
    left = 2**98
    fixed = set()
    for k in range(31, 0, -1):
        if not left:
            break
        n = max(t for t in range(k, 129) if comb(t, k) <= left)
        yield n, k, frozenset(fixed)
        left -= comb(n, k)
        fixed.add(n)
    assert left == 0


@cache
def free_row(s, p, m, j):
    if s + p + m + j == 0:
        return [1] + [0] * 31
    a, b, c, d = powers(1, 16)
    if s:
        return multiply(free_row(s - 1, p, m, j), a, 0, 0)
    if p:
        return multiply(free_row(s, p - 1, m, j), b, 0, 0)
    if m:
        return multiply(free_row(s, p, m - 1, j), c, 0, 0)
    return multiply(free_row(s, p, m, j - 1), b, c, d)


def colex(site, groups):
    a, b, c, d = powers(1, 16)
    value = 0
    for n, k, fixed in layers():
        counts = [0, 0, 0, 0]
        factor = 1
        mixed = []
        for group in groups:
            ind = [(site - j) % 128 for j in group]
            live = tuple(1 if i < n else 2 if i in fixed else 0 for i in ind)
            if len(group) == 1:
                counts[0] += live == (1,)
                if live == (2,):
                    factor *= a
            else:
                x, y = live
                counts[1] += (x, y) == (1, 0)
                counts[2] += (x, y) == (0, 1)
                counts[3] += (x, y) == (1, 1)
                if (x, y) == (2, 2):
                    factor *= d * UNIT
                elif (x, y) == (2, 0):
                    factor *= b
                elif (x, y) == (0, 2):
                    factor *= c
                elif x + y == 3:
                    mixed.append(b if x == 2 else c)
        row = free_row(*counts)
        for first in mixed:
            row = [
                first * v + (d * UNIT * row[j - 1] if j else 0)
                for j, v in enumerate(row)
            ]
        value += row[k] * factor
    return F(value, UNIT**31 * 2**98)


def middle_coeff(k):
    def component(phase):
        lower, upper = 0, 0
        for z in range(256):
            val = 2 * (((z + 8) // 16 + 8) % 16 - 8) ** 2 - 43
            a, b = cos(2 * z * k + phase)
            lower += min(a * val, b * val)
            upper += max(a * val, b * val)
        return max(-lower, upper)

    return F(1 + isqrt(component(0) ** 2 + component(128) ** 2), 512 * GRID)


def active_cells():
    rows = set(range(60)) | set(range(65, 109))
    counts = []
    for p in range(1024):
        live = sum((p + 1024 * b - 15808) // 128 in rows for b in range(30))
        low = [z // 48 for b in range(12) if (z := 1024 * b + p) // 16 % 3 == 0]
        assert len(low) == 4
        for j in low:
            assert sum(16768 <= 256 * r + j < 28032 for r in range(110)) == 44
        counts.append(live)
    assert min(counts) == 12
    return counts


def main():
    assert bias(44) <= F(1, 2**96)
    fourier_mass()
    active_cells()
    groups = packed_sites()
    values = [colex(i, groups) for i in range(128)]
    main_term = (
        4
        * (middle_coeff(1) + middle_coeff(127))
        * sum(
            (2 - (i % 4 == 0)) * (FIELD * value + bias(44) * 4**31)
            for i, value in enumerate(values)
        )
    )
    rest = (
        448
        * 2
        * FIELD
        * sum(middle_coeff(k) * full_supports(k) for k in range(2, 127) if k % 16)
    )
    print("T1, L1 low and slots per L1 column", 12, 4, 44)
    print(
        "first harmonic, other harmonics in millionths",
        ceil(main_term * 10**6),
        ceil(rest * 10**6),
    )
    assert main_term < F(76632, 1000)
    assert rest < F(17, 1000)


if __name__ == "__main__":
    main()
