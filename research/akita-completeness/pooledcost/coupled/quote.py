from math import ceil
from pathlib import Path
import json, sys
from collections import defaultdict
from hashlib import sha256
from curves import (
    MASS,
    BANDS,
    COPIES,
    BITS,
    S,
    low_profiles,
    centered,
    middle,
    high_profiles,
    combine,
    guides,
    layouts,
    up,
)
from spancount import moments
from transfer import transfer, SLOPE

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

STEP = 64


def tariff(p):
    vertices = []
    for j, v in enumerate(p):
        while len(vertices) > 1:
            a, b = vertices[-2:]
            if (p[b] - p[a]) * (j - b) < (v - p[b]) * (b - a):
                break
            vertices.pop()
        vertices.append(j)
    assert vertices[0] == 0 and vertices[-1] == 14336
    for a, b, c in zip(vertices, vertices[1:], vertices[2:]):
        assert 0 <= (p[b] - p[a]) * (c - b) < (p[c] - p[b]) * (b - a)
    for a, b in zip(vertices, vertices[1:]):
        for t in range(a, b):
            slack = (p[t] - p[a]) * (b - a) - (p[b] - p[a]) * (t - a)
            assert 0 <= slack < b - a


def tariffs(path):
    c, p, b = json.loads(path.read_text())
    assert (
        sha256(json.dumps([c, p]).encode()).hexdigest()
        == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
    )
    assert len(c) == 2851 and c[0] == 0 and c[-1] == S and c == sorted(c)
    assert b == [k for k, n in enumerate(BANDS) for _ in range(n)]
    assert len(p) == 4 and all(
        len(v) == 14337 and v[0] > 1 and v == sorted(v) for v in p
    )
    for row in p:
        tariff(row)
    return guides(c), p


def peak(guide, floors, atoms, i, uncovered):
    m = COPIES[i]
    base = BITS[i] + uncovered * 14336 + m - 1

    def quote(y):
        total = 0
        for mass, v in atoms:
            j, z = divmod(y + v, 50)
            total += mass * ((50 - z) * guide[j] + z * guide[j + 1])
        return up(total, 50 * MASS)

    top = -(10**30)
    start = quote(base)
    for l in range(0, 14336, STEP):
        end = quote(base + m * (l + STEP))
        slope = end - start
        z = start * STEP
        for e in range(l, l + STEP):
            top = max(top, z - floors[e])
            z += slope
        start = end
    return up(max(top, start * STEP - floors[-1]), STEP)


def poly(values, mu):
    minimum = min(values)
    total = max(values) - minimum
    mu1, mu2 = [ceil(10**7 * v) for v in mu[1:3]]
    best = 10**30
    for j in range(65):
        c1 = total * j // 64
        c2 = total - c1
        c0 = up(
            max(
                4096 * value - c1 * 64 * (64 - h) - c2 * (64 - h) ** 2
                for h, value in enumerate(values)
            ),
            4096,
        )
        assert c0 >= minimum
        best = min(best, c0 + up(c1 * mu1 + c2 * mu2, 10**7))
    return best, minimum


def charges(guide, p):
    floors = [[(v - 1) * m * (SLOPE * STEP) for v in row] for m, row in zip(COPIES, p)]
    midd = middle()
    low = list(low_profiles(6))
    mark = centered(4820, 14336, 425)
    mus = moments(2)
    rates = {}
    for (d, w), h in high_profiles().items():
        for k, chosen in [(0, True), (1, False), (1, True), (2, False)]:
            costs = [[] for _ in BANDS]
            for lo, hi, f in low if chosen else [(0, 1, None)]:
                atoms = combine(midd, h, *([mark] * k), *([f] if f else []))
                assert max(t for _, t in atoms) <= 3 * 28672
                for i in range(4):
                    value = peak(
                        guide[i // 2], floors[i], atoms, i, 2 - k - int(chosen)
                    )
                    costs[i].extend([value] * (hi - lo))
            for i, values in enumerate(costs):
                for kind in [0, 1, 2] if chosen else [-1]:
                    name = (d, w, i, k, kind)
                    if chosen:
                        val, shift = poly(values, mus[kind])
                    else:
                        val = shift = values[0]
                    rates[name] = (val, shift)
    return rates


def compute(table):
    box = defaultdict(list)
    floor = 0

    for (full, d, r, i, f), cells in layouts():
        assert sum(cells.values()) == 512
        value = sum(n * table[key][0] for key, n in cells.items())
        minimum = sum(n * table[key][1] for key, n in cells.items())
        floor = min(floor, minimum)
        box[full, d].append((value, r, i, f))
    for key, v in sorted(box.items()):
        print(
            "all slices, residues, layouts, highest, windows, i, start",
            *key,
            len(v),
            *max(v),
        )
    total = max(max(v)[0] for v in box.values())
    print("maximum cost and layout floor", total, floor)
    return total, floor


if __name__ == "__main__":
    rates = charges(*tariffs(Path(sys.argv[1])))
    print("price classes", len(rates))
    transfer(*compute(rates))
