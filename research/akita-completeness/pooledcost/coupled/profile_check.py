from fractions import Fraction as F
from math import ceil, isqrt
from collections import Counter
from itertools import product
from hashlib import sha256
from pathlib import Path
import sys
import json
from sparse_profile import summary, overflow

ROOT = Path(__file__).resolve().parents[2]
Q = 2**32 - 99
GAP = 512 * 10**9 - F(3, 5) * 509958579976
S = 512 * 10**9
RATE = F(1000, 199) / GAP
SEL = F(1003291, 10**6)
DENSITY = F(2**32, Q) ** 4
TV = F(9, 2 * Q**2)
K = 10**6


def verify_quotes():
    assert (
        sha256((ROOT / "pooledcost/Statement.lean").read_bytes()).hexdigest()
        == "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"
    )
    levels, rates, bands = json.load(open(sys.argv[1]))
    assert (
        sha256(json.dumps([levels, rates]).encode()).hexdigest()
        == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
    )
    assert bands == [0] * 80 + [1] * 160 + [2] * 32 + [3] * 240
    g = [levels[0], levels[1]]
    for i in range(2, 3500):
        g.append(max(levels[min(i, 2850)], 2 * g[-1] - g[-2]))
    assert all(3 <= len(row) and row == sorted(row) for row in rates)
    hist = Counter(
        (sum(v * v for v in d) * 56 + 49) // 50 for d in product(range(-8, 8), repeat=4)
    )
    assert min(hist) == 0 and max(hist) == 287
    h = [hist[t] for t in range(288)]
    mass = h + [0]
    for j in reversed(range(288)):
        mass[j] += mass[j + 1]
    values = []
    for offset in range(3200):
        v = [0] * 289
        for j in reversed(range(288)):
            v[j] = v[j + 1] + g[offset + j] * h[j]
        values.append(v)
    quotes = json.load(open("prices_open.json"))
    for i in range(4):
        m = 4 if i == 1 else 5
        p = rates[i]
        assert min(p) > 1 and g[-1] < K * m * (p[0] - 1)
        for v in range(1722):
            assert quotes[i][v] >= 0
        prior = {}
        for floor in reversed(range(14337)):
            high = m * floor + (m - 1) + 224 * (i in [1, 2]) + 49 * (i < 2)
            a = (high + 49) // 50
            prior[a] = m * (p[floor] - 1)
        best = [0] * 1722
        for a, w in prior.items():
            j = 288
            for v in range(1722):
                if i < 2:
                    while j and 5 * g[a + v + j - 1] > 3 * w:
                        j -= 1
                    num = 5 * values[a + v][j] - 3 * w * mass[j]
                else:
                    num = max(0, 5 * g[a + v] - 3 * w)
                best[v] = max(best[v], (num * 10**12 + w - 1) // w)
        for v, val in enumerate(best):
            exact = F(val, 5 * 16**4 if i < 2 else 5)
            assert quotes[i][v] == ceil(DENSITY * exact + TV * 10**12 * K)
        print("verified interval maxima", i, len(prior), len(best))
    return quotes


def verify_layout():
    cap = {(d, w): (u, r) for d, w, u, r, k, s in summary()}
    maxima = {key: (0, 0) for key in cap}
    for mask in range(1, 16):
        d = mask.bit_count()
        m = [0, 4, 6, 7, 8][d]
        live = [bool(mask >> (row % 4) & 1) or row == 109 for row in range(110)]
        assert sum(live) <= [0, 29, 56, 83, 110][d]
        full = (14336, 103000)
        small = (224 * m * m, min(103000, 1792 * m * m))
        image = (8200, 38000)
        binary = (224, 1792)
        zero = (0, 0)
        cells = ([full] * 32 + [small] * 16) * 256
        for status in live:
            cells.extend([full if status else zero] * 32)
        for status in live:
            cells.extend([image if status else zero] * 128)
        assert len(cells) == 29888
        cells[-192:] = [full] * 192
        cells.extend(
            [full] * 240
            + [binary] * 320
            + [full] * 16
            + [binary] * 64
            + [full] * 8
            + [zero] * 184
        )
        assert len(cells) == 30720
        for p in range(512):
            w = live[((p + 64) // 128) % 4]
            group = cells[p::512]
            assert len(group) == 60 and group.count(image) in ([27, 28] if w else [0])
            u, r = map(sum, zip(*group))
            pu, pr = maxima[d, w]
            maxima[d, w] = max(u, pu), max(r, pr)
    assert maxima == cap
    for x, y, z in product(range(-8, 8), repeat=3):
        assert 126976 * z * z <= 3 * (256 * z + 16 * y + x) ** 2 + 83776
    print(
        "verified all forward packed layouts, 7680 mask and channel pairs, 4096 balanced triples"
    )


def verify_thresholds(prices):
    selected = json.load(open("selected.json"))
    assert len(selected) == len(summary()) == 7
    for (d, w, u, r, k, s), row in zip(summary(), selected):
        assert k >= F(189, 155) * (F(1774, 1000) * F(14, 100000) * r + 11)
        assert s**2 >= (F(189, 155)) ** 2 * ((F(14, 100000) * r) ** 2 + 121)
        assert len(row) == 4
        totals = []
        for (y, params), cost in zip(row, prices):
            U, A, B, a, b, t = params
            assert (U, A, B) == (u, k, s)
            assert 0 <= a and 0 <= b and 0 <= t and 17094 <= y <= 22000
            t *= 1000
            center = (
                a * ((1000 * k) ** 4 + 3 * t**4) + b * ((1000 * s) ** 2 + t**2) * 10**12
            )
            assert center < 1480 * 10**24
            best = 0
            for v in range(1 + (y + 28672 + 49) // 50):
                H = max(0, 50 * v - 49 - y)
                rem = 17 * (1 + isqrt(22000 * 4096**2 - 1))
                raw = max(0, isqrt(H * 256**2 * 4096**2) - rem)
                x1 = (1000 * (126976 * H - 448 * 83776) - 3 * 54408 * U) // 126976
                x2 = (3 * 1000 * raw**2 - 3 * 54408 * U * 4096**2) // (126976 * 4096**2)
                x = max(-t, x1, x2)
                pay = (x + t) ** 2 * (a * ((x - t) ** 2 + 2 * t**2) + b * 10**12)
                best = max(best, cost[v] * 10**18 - pay)
            assert center + best <= 1480 * 10**24
            totals.append(ceil(F(center + best, 10**18)))
        print(
            "residues, T1 available, thresholds, max micro-ppm",
            d,
            w,
            [x[0] for x in row],
            max(totals),
        )
    for d in range(1, 5):
        x = overflow(d)
        print("overflow upper", d, ceil(x * 10**18))
    opening = F(204, 10**12)
    errors = (
        F(251, 250) * F(218, 2**289)
        + 13888 * F(794, 10**18)
        + SEL * max(overflow(d) for d in range(1, 5))
    )
    assert opening + errors < F(216, 10**12)
    assert 10**9 * RATE * S * (opening + errors) < 3
    assert ceil(10**9 * RATE * SEL * (S - F(3, 5) * 7726610880)) == 12415777081
    print(
        "exception in ppb",
        ceil((opening + errors) * 10**18) / 10**9,
        "price ppb ceiling 3",
        "rate 12415777081",
    )


if __name__ == "__main__":
    verify_layout()
    verify_thresholds(verify_quotes())
