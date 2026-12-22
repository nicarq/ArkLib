from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from math import ceil, factorial
from itertools import product
from hashlib import sha256
import sys, os, json

root = Path(os.environ["R"])
source = root / "pooledcost" / "coupled"
sys.path.insert(0, str(source / "side"))
from spancount import moments
from fixed_parity import curves

C, p, band = json.loads(Path(os.environ["TARIFF"]).read_text())
assert (
    sha256(json.dumps([C, p]).encode()).hexdigest()
    == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
)
masks = [5, 4, 5, 5]
bits = [0, 224, 224, 0]
q = 2**32 - 99
S = 512 * 10**9
P = 10**9
L = 10**6
select = F(1000421, L)
top = 154111910501
floor = -7813954196
eta = F(123016351, 10**12)


def sparse():
    buf = {}
    tail = F(888**2, 2 * 31 * 16 * 15)
    assert 2 * 524288 / sum(tail**i / factorial(i) for i in range(130)) < F(11, 10**18)
    assert 256 * 4 - 8 * 16 - 8 == 888
    for r in range(4):
        slices = [
            {(16768 + 11 * i) // 256 % 8 for i in range(128 * k, 128 * k + 128)}
            for k in range(7)
        ]
        assert all(not all(a in s for s in slices) for a in (r, r + 4))
    for dim in (1, 2):
        gap = 8 // dim
        cap = 3 if dim == 1 else 4
        for a in range(gap):
            assert sum(r % gap == a for r in range(109)) + 1 <= (15 if dim == 1 else 29)
            cells = [(14336, 103000)] * 30720
            for k in range(256):
                for z in range(48 * k + 32, 48 * k + 48):
                    cells[z] = (224 * cap * cap, 1792 * cap * cap)
            for r in range(109):
                for z in range(12288 + 32 * r, 12288 + 32 * (r + 1)):
                    if r % gap != a:
                        cells[z] = (0, 0)
                for z in range(15808 + 128 * r, min(29696, 15808 + 128 * (r + 1))):
                    cells[z] = (8200, 38000) if r % gap == a else (0, 0)
            for x in range(1024):
                if x >= 840:
                    cells[29696 + x] = (0, 0)
                elif 432 <= x < 752 or 768 <= x < 832:
                    cells[29696 + x] = (224, 1792)
            for h in range(512):
                key = (
                    dim,
                    any(t == (8200, 38000) for t in cells[h::512]),
                    (h // 32) % gap == a,
                )
                pair = tuple(sum(t) for t in zip(*cells[h::512]))
                buf[key] = tuple(map(max, pair, buf.get(key, (0, 0))))
    out = {}
    for key, (u, r) in buf.items():
        a = F(r * 14, 10**5)
        z = F(189, 155)
        h = 296 + ceil(F(1286 * u, L))
        s = next(b for b in range(1000) if b**2 >= z**2 * (a * a + 121))
        k = ceil(z * (F(1774, 1000) * a + 11))
        out[key] = (h, s, k)
    return out


def slopes(lines):
    cap = min(a for a, b in lines if b == 0)
    keep = sorted(set((a, b) for a, b in lines if a <= cap))
    a, b = keep.pop(0)
    out = [(a, b)]
    for c, d in keep:
        if c == out[-1][0]:
            continue
        while len(out) > 1:
            x, y = out[-2]
            z, t = out[-1]
            if (y - t) * (c - z) > (t - d) * (z - x):
                break
            out.pop()
        out.append((c, d))
    assert out[-1][1] == 0
    delta = Counter()
    delta[0] = out[-1][0]
    for (a, b), (c, d) in zip(out, out[1:]):
        if b <= d:
            delta[0] += a - c
        else:
            bp = ceil(F(P * (b - d), L * (c - a)))
            if bp < P:
                delta[bp] += a - c
    return delta


def centered(h, s, k, cap):
    lines = [(0, h * L), (cap, 0)]
    a = 8
    while a < cap + s:
        b = ceil(F(L * s * s, 4 * a))
        lines.append((max(0, h + a - (b // L)), b))
        if k > 0:
            lines.append((h + a, ceil(F(27 * L * k**4, 256 * a**3))))
        a = ceil(F(a * 13, 10))
    return slopes(lines)


def atoms(deltas):
    v = 0
    for t in deltas:
        v += t[0]
    xs = sorted({0, P} | {p for t in deltas for p in t})
    z = []
    for x, y in zip(xs, xs[1:]):
        z.append((v, y - x))
        v += sum(t[y] for t in deltas)
    assert sum(m for _, m in z) == P and min(v for v, _ in z) >= 0
    return z


def guide():
    g = [0, C[1]]
    while len(g) < 3900:
        g.append(max(C[min(2850, len(g))], 2 * g[-1] - g[-2]))
    grid = Counter({0: 1})
    for _ in range(4):
        h = Counter()
        for digit in range(-8, 8):
            for x, v in grid.items():
                h[x + 56 * digit**2] += v
        grid = h

    def interp(x):
        i, r = divmod(x + 49, 50)
        return 50 * g[i] + r * (g[i + 1] - g[i])

    a = []
    b = []
    for i in range(3456):
        y = sum(n * interp(50 * i + t) for t, n in grid.items())
        a.append(
            ceil(
                (
                    F(2**32, q) ** 4 * y / 65536
                    + F(9, 2 * q * q) * interp(50 * i + 14336)
                )
                / 50
            )
        )
        b.append(ceil(F(interp(50 * i), 50)))
    return a, b


def peaks(g, prices, grid, band, uncovered):
    m = masks[band]
    off = bits[band] + 14336 * uncovered + m - 1
    selfgrid = []
    for t, n in grid:
        i, r = divmod(off + t, 50)
        selfgrid.append((i, n * (50 - r), n * r))
    steps = []
    for energy in range(0, 14337, 64):
        q0, t0 = divmod(m * energy, 50)
        v = 0
        for i, lo, hi in selfgrid:
            a = q0 + i
            if hi + t0 * (lo + hi) // 50 >= lo + hi:
                s = lo - t0 * (lo + hi) // 50
                v += (lo + hi + s) * g[a + 1] - s * g[a + 2]
            else:
                s = lo - t0 * (lo + hi) // 50
                v += s * g[a] + (lo + hi - s) * g[a + 1]
        steps.append(-(-v // (50 * P)))
    val = max(steps[-1] - 8 * m * (prices[-1] - 1), -(10**18)) * 64
    for e in range(14336):
        i, r = e >> 6, e % 64
        u = (64 - r) * steps[i] + r * steps[i + 1] - 512 * m * (prices[e] - 1)
        if u > val:
            val = u
    return -(-val // 64)


def checkrate():
    high = sparse()
    digits = curves()
    mom = moments(12)
    mark = centered(4820, 425, 0, 14336)
    low = [
        slopes([(224 * i * i, ceil(L * r[h])) for i, r in enumerate(digits)])
        for h in range(129)
    ]
    mid = slopes(
        [
            (896 * i, 224 * b)
            for i, b in enumerate(
                [*map(int, (source / "middle" / "hinges.txt").read_text().split()), 0]
            )
        ]
    )
    g = guide()
    poly = json.loads(Path(__file__).with_name("certificate.json").read_text())
    claimed = {
        tuple(a): tuple(b)
        for a, b in json.loads(Path(__file__).with_name("rates.json").read_text())
    }
    hits = 0
    for loc, (h, s, k) in high.items():
        base = [centered(h, s, k, 28672), mid]
        for n, active in [(2, 0), (1, 0), (1, 1), (0, 1)]:
            opts = low if active else [Counter()]
            laws = [atoms([*base, d] + [mark] * n) for d in opts]
            for i in range(4):
                y = [peaks(g[i // 2], p[i], z, i, 2 - active - n) for z in laws]
                for v in ([0, 2] if loc[0] == 1 else [0, 1, 2]) if active else [-1]:
                    key = (*loc, i, n, v)
                    quote, minimum = claimed[key]
                    hits += 1
                    assert min(y) == minimum
                    if not active:
                        assert quote == minimum
                        continue
                    c = poly[str(key)]
                    assert len(c) == 13 and min(c[1:]) >= 0
                    for j, value in enumerate(y):
                        a = F(0)
                        for b in reversed(c):
                            a = b + a * F(64 - j, 64)
                        assert a >= P * value
                    assert ceil(sum(x * b for x, b in zip(mom[v], c)) / P) == quote
        print("checked", loc, h, s, k, flush=True)
    assert hits == len(claimed)
    print("rates", hits, flush=True)
    return claimed


def layout(costs):
    physical = [(3 * p % 512, p) for p in range(512)]
    results = {}
    for r in range(8):
        for s in [1, 2]:
            if s == 2 and r >= 4:
                continue
            T = {
                (15808 + 128 * d + x) % 1024 for d in (r, r + 4)[:s] for x in range(128)
            }
            for i in range(64):
                B = {
                    (48 * ((16768 + 11 * i + t) % 256) + x) % 1024
                    for t in range(11)
                    for x in range(16)
                }
                marks = T | B
                for full, f in [(False, 152), (False, 153)] + (
                    [(True, 153)] if s == 2 else []
                ):
                    targets = {
                        (48 * (f + l) + x) % 1024 for l in range(32) for x in range(16)
                    }
                    a = b = 0
                    for j, p in physical:
                        q0 = (p - 2 * 171) % 512
                        w = (15808 + 128 * r + (q0 + 64) % 128) % 512 == q0
                        t = (q0 // 32 - r) % (8 // s) == 0
                        pair = {p, p + 512}
                        n = len(pair & marks)
                        tag = (
                            -1
                            if pair & marks & targets
                            else 1
                            if full
                            else 2
                            if j in range(384, 430, 3)
                            else 0
                        )
                        cost, minimum = costs[s, w, t, band[j], n, tag]
                        a += cost
                        b += minimum
                    assert b >= floor
                    results[full, s] = max(a, results.get((full, s), 0))
    print("geometry", results, flush=True)
    assert max(results.values()) == top
    v = ceil(select * (top - floor) + eta * (S - floor))
    assert v == 162057981102
    D = (
        F(1000, 199)
        / (S - F(3, 5) * 509958579976)
        * (S - F(15037, 25000) * (S - floor - v) / 8)
    )
    assert ceil(D * P) == 11832063256
    print("joint ppb", ceil(D * P))


if __name__ == "__main__":
    assert __debug__
    layout(checkrate())
