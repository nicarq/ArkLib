from fractions import Fraction
from functools import cache
from math import factorial
from pathlib import Path

assert __debug__
UNIT = 10**9
STEP = 10**6
S = 1 << 128
PRICE = 499200000000
COUNT = (432, 80)
DEN = (256, 40)
ROOT = Path(__file__).resolve().parent
TABLES = (
    (12, 1600, 47800, 53100, 146),
    (12, 2000, 49700, 55000, 148),
    (12, 2500, 51000, 56300, 148),
    (12, 3000, 51100, 56500, 175),
    (10, 2500, 49400, 54700, 181),
    (8, 2500, 48300, 53600, 176),
    (6, 4000, 48200, 53700, 219),
    (12, 2500, 49500, 54800, 141, True),
    (12, 3000, 51700, 57100, 141),
    (12, 2500, 51100, 56400, 141),
    (12, 2000, 50000, 55300, 141),
)


def ceildiv(x, y):
    return -(-x // y)


@cache
def angular(i, direct):
    rows = []
    for flag, name in ((0, "single.txt"), (1, f"../l3/direct{11 + i}.txt")):
        if direct and not flag:
            continue
        lines = (ROOT / name).read_text().splitlines()
        shift = 0 if direct else flag * 4816
        for j, line in enumerate(lines):
            v, p = map(int, line.split())
            assert v == 50 * j
            rows.append((max(0, v - 49) + shift, p))
        assert p == 512 * UNIT
    return rows


def powers(rate):
    upper = [S]
    lower = [S]
    for _ in range(159000):
        lower.append((STEP + rate) * lower[-1] // STEP)
        upper.append(ceildiv((STEP + rate) * upper[-1], STEP))
    return lower, upper


def logarithms(d, lower, upper):
    j = 0
    levels = []
    for x in range(-90000, 110000):
        w = lower[x] if x >= 0 else S * S // upper[-x]
        while d * (upper[j + 1] - S) <= w:
            j += 1
        levels.append(j * UNIT)
    return levels


def envelope(rows, price, counts):
    def cost(a):
        total = price * a
        for count, row in zip(counts, rows, strict=True):
            total += count * min(y - p * a for p, y in row)
        return total

    l, r = 0, 6000
    while r > l:
        mid = (l + r) // 2
        if cost(mid) < cost(mid + 1):
            l = mid + 1
        else:
            r = mid
    return cost(l) // UNIT, l


def budget(
    k,
    rate,
    c0,
    c1,
    b,
    direct=False,
    *,
    weights=DEN,
    counts=COUNT,
    price=PRICE,
    caps=(160000, 160000),
):
    assert factorial(k) * Fraction(11, 4) ** k < 16 * k**k
    down, up = powers(rate)
    logs = [logarithms(d, down, up) for d in weights]
    fee = 16 * 2**b
    for d, n in zip(weights, counts, strict=True):
        fee *= Fraction(d + 1, d) ** n
    goal = next(
        i for i, l in enumerate(down) if l * fee.denominator >= fee.numerator * S
    )
    hi = ceildiv(goal, k)
    scans = 0
    while hi > 0:
        rows = []
        for i, c in enumerate((c0, c1)):
            assert c + hi <= 90000
            rows.append(
                [
                    (p, logs[i][v + 90000 - c - hi])
                    for v, p in angular(i, direct)
                    if v <= caps[i]
                ]
            )
        best, a = envelope(rows, price, counts)
        lo = max(0, ceildiv(goal - best, k))
        assert lo < hi, (k, rate, b, lo, hi, a, goal, (lo - hi) * k * rate / STEP)
        hi = lo
        scans += 1
    print(k, rate, b, scans, flush=True)


if __name__ == "__main__":
    assert all(factorial(k) * Fraction(11, 4) ** k < 16 * k**k for k in range(1, 13))
    for row in TABLES:
        budget(*row)
