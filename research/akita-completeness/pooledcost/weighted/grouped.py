import sys
from fractions import Fraction as F
from math import ceil, isqrt
from pathlib import Path

from scalar import grid
from variable import BANDS, DENSITY

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "fourword/residual"))
from envelope import grids

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

DEN = 10**14
PPM = 10**6
MASS = F(99999, 100000)
WIDTHS = (80, 160, 32, 240)
PARAMS = (
    (1864, 3100, 8148, 1300),
    (1432, 2400, 5467, 1290),
    (3252, 6200, 16433, 1295),
    (3296, 6200, 16989, 1295),
)
CAP = 16500


def moment_ratio(h):
    root = 1 + isqrt(65536 * h * PPM**2)
    linear = (126976 * h - 448 * 83776) * PPM**2
    quad = 3 * max(0, root - 1668 * PPM) ** 2
    num = 1000 * max(linear, quad) - 3 * 54408 * 860160 * PPM**2
    z = max(0, -(-num // (126976 * PPM**2)))
    if not z:
        return 0

    def admissible(t):
        return 1056000**2 * t >= PPM * z**2 and (
            1885000**4 * (t + PPM) * t**3 >= PPM * z**4 * (t**3 + PPM**3)
        )

    low, high = 0, 10**10
    while high - low > 1:
        mid = (low + high) // 2
        if admissible(mid):
            high = mid
        else:
            low = mid
    assert high > 0 and admissible(high)
    return high


def coefficients():
    text = (HERE / "bands.tsv").read_text().splitlines()
    assert text[0].split() == ["band", "low", "high", "b100", "c100"]
    rows = [[] for _ in range(4)]
    for line in text[1:]:
        i, lo, hi, b, c = map(int, line.split())
        assert i in range(4) and min(b, c) >= 0 and lo < hi
        assert lo == (rows[i][-1][1] if rows[i] else 0)
        rows[i].append((lo, hi, b, c))
    assert all(row[-1][1] == param[0] for row, param in zip(rows, PARAMS, strict=True))
    return rows


def check_line(quote, ratio, band, row):
    lo, hi, b, c = row
    a, k, d, _ = PARAMS[band]
    assert 100 * a + 7 * b + 49 * c <= d * 7**4
    peak, target = 0, 0
    for x in range(7000, -7001, -1):
        value = a * DEN + b * x * 10**9 + c * (x * x - 629408) * 10**6 - d * x**4
        peak = max(peak, value)
        target = max(target - k * 10**11, value)
        if target <= lo * DEN:
            continue
        y = x + 19264
        start = (y + 49) // 50
        fee = min(target, hi * DEN)
        for v in range(start, start + 129):
            h = max(0, 50 * v - 49 - y)
            if quote[v] * DEN >= target * PPM + ratio[h] * fee:
                break
        else:
            raise ValueError((band, lo, hi, x, target))
    assert peak <= CAP * DEN and target <= 0
    return ceil(F(peak, DEN))


def average(counts, term):
    return DENSITY * F(sum(n * term(i) for i, n in enumerate(counts)), sum(counts))


def margin(i, rates, counts, rows):
    a, k, d, weight = PARAMS[i]
    m, ref, l, _, _ = BANDS[i]
    assert rates[4816] == ref
    assert all(ref + l * (e - 4816) <= p for e, p in enumerate(rates))
    t = F(ref * weight, 1000)
    upper = average(counts, lambda e: rates[e])
    tail = average(counts, lambda e: max(0, rates[e] - t))
    tangent = average(counts, lambda e: max(0, ref + l * (e - 4816) - t))
    lower = MASS * ref - 11 * l - tangent
    assert 0 < lower < upper < t
    if a >= 1480:
        base = (a - 1480) * lower - 1480 * tail
    else:
        base = (a - 1480) * upper - a * tail
    b = max(row[2] for row in rows)
    c = max(row[3] for row in rows)
    loss = F(38 * b + 95 * c + 1492 * d, 100000) + F(k * 23, 1000)
    count = WIDTHS[i] * m
    return count * (base - t * loss), count * t


def premises():
    assert F(723630682, 1000) - 629408 < 95000
    assert F(932353249064964, 625) < 1492 * 10**9
    assert F(228, 900) ** 24 + F(8047, 10**11) < 1 - MASS
    assert (
        1470 * (DENSITY - MASS)
        + DENSITY * F(27 * 74125360509, 256 * 1470**3)
        + F(1, 1000)
        < 10
    )
    assert 666**2 >= 442000
    assert 1668**2 <= 17**2 * 9632
    assert 1 + F(5 * 17, 8 * 196) * (F(666 + 38, 2) + F(442000, 9632)) < 23
    total = 512 * 10**9
    ref = 509958579976
    vmax = ref + F(3, 2) * (total - F(3, 5) * ref)
    assert vmax < 820 * 10**9 and PPM * (total / vmax - F(3, 5)) > CAP


def main():
    premises()
    table, _, rates, bands = grids()
    assert bands == [i for i, n in enumerate(WIDTHS) for _ in range(n)]
    ratio = [moment_ratio(h) for h in range(6401)]
    counts = grid(False)
    total = scale = F()
    for i, rows in enumerate(coefficients()):
        choices = [q for (b, cap, size), (q, _) in table.items() if b == i]
        assert len(choices) == (24 if i < 2 else 1)
        quote = [max(0, min(v) - 1) for v in zip(*choices, strict=True)]
        peak = max(check_line(quote, ratio, i, row) for row in rows)
        change, mass = margin(i, rates[i], counts, rows)
        total += change
        scale += mass
        print(
            "band, intervals, ceiling, margin floor",
            i,
            len(rows),
            peak,
            change // 1,
            flush=True,
        )
    assert total > 57500 * 10**9
    assert scale < 631 * 10**9
    assert 57 * 10**12 > (CAP - 1480) * 631 * 10**9 * F(6, 1000)
    assert 57500 > 820 * 70
    print("total margin floor, clipped weight ceiling", total // 1, ceil(scale))
    print("probability floor in billionths", (10**9 * total) // ((CAP - 1480) * scale))
    print("excess floor in thousandths", 1000 * total // (820 * 10**9))


if __name__ == "__main__":
    main()
