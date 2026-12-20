from bisect import bisect_right
from functools import cache

import check as c
from exact import FULL, V, fees, rates

import high

VS = 65000
LIMIT = 66000
BINS = (3000, 4000, 4816, 5200, 6000, 8000, 10000, 12000, 14336)


@cache
def penalties(i, d, floor):
    out = []
    knots = [(h, v.denominator) for h, v in zip(c.KNOTS, rates(i, d)) if h >= floor]
    for v in range(VS + 1):
        a, b = high.wall(i, LIMIT)[v + d]
        best = None
        for h, t in knots:
            x = 37 * max(0, max(0, v - 1 - h) ** 2 - V) ** 2
            y = 25000 * t
            if best is None or x * best[1] < y * best[0]:
                best = (x, y)
        if best[0] * b > a * best[1]:
            a, b = best
        if v:
            assert out[-1][0] * b <= a * out[-1][1]
        out.append((a, b))
    return out


def scan(i, params):
    m = high.M[i]
    row = [(0, 1)] * (LIMIT + 1)
    prev = 0
    out = []
    for end in BINS:
        for x in range(prev, end + 1):
            w = m * (high.P[i][x] - 1)
            s = 19264 + high.FIX[i] + m * (x + 1) - 1
            for j in range(
                bisect_right(high.C, 3 * w // 5),
                min(len(high.C), (s + LIMIT + 49) // 50 + 1),
            ):
                k = 50 * j - 49 - s
                a = 5 * high.C[j] - 3 * w
                if a * row[k][1] > row[k][0] * w:
                    row[k] = (a, w)
        prev = end + 1
        values = []
        for d, floor in params:
            table = penalties(i, d, floor)
            cur = 0
            guard = 1000
            for k, (n, w) in enumerate(row):
                if n:
                    while cur <= VS and 5 * w * table[cur][0] < n * table[cur][1]:
                        cur += 1
                    guard = min(guard, k - cur)
            assert guard >= d
            values.append(guard)
        out.append(values)
    return out


if __name__ == "__main__":
    params = ((0, c.LO), (0, 1150), (100, c.LO), (100, 1150))
    rows = [scan(i, params) for i in range(4)]
    print("guard increment and minimum center", params)
    for end, blocks in zip(BINS, zip(*rows)):
        print("floor through", end, *map(min, zip(*blocks)), flush=True)
    for spec in ((5, 1, 1, 2), (5, 1, 1, 1), (5, 1, 2, 2)):
        for d, floor in params:
            print("fees", spec, d, floor, *fees(FULL, spec, d, floor), flush=True)
