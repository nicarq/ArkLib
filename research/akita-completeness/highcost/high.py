import itertools
import json
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import ceil, comb, factorial, isqrt, prod
from pathlib import Path
from sys import argv, path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
ROOT = Path(__file__).resolve().parents[1]
path[:0] = [str(ROOT / "reference"), str(ROOT / "residue")]
from geometry import source
from prices import square_cdf
from verify import GRID, cos_bound

C, P, columns = json.loads(Path(argv[1]).read_text())
raw = json.dumps([C, P]).encode()
assert (
    sha256(raw).hexdigest()
    == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
)
assert [columns.count(i) for i in range(4)] == [80, 160, 32, 240]
Q = 2**32 - 99
DENSITY = F(201, 200)
SELECT = F(251, 250)
PROB = 10**9
BETA = F(37, 25000)
SIGMA = F(352, 7)
S = 512 * PROB
G = S - F(3, 5) * 509958579976
FACTOR = 5 * F(200, 199) / G
CELL = 14336
FULL = 2 * CELL
PEAK = 103000
M = (5, 4, 5, 5)
N = (80, 160, 32, 240)
FIX = (4816, 5040, 224, 0)
LO, HI = 296, 1557
K = F(171, 10**6)
XI = F(1465, 10**6)
GRIDP = tuple(F(j, 16 * 2**k) for k in range(60) for j in range(16, 8, -1)) + (
    F(1, 2**60),
)
ORDERS = tuple(range(4, 49, 2))
WALLEND = 59000
SCALE = 10**6


def up(x, scale=SCALE):
    return F(ceil(x * scale), scale)


def root(x, s, scale=1):
    n = ceil(x * scale**s)
    a, b = 0, 2 ** ((n.bit_length() + s - 1) // s)
    while b - a > 1:
        k = (a + b) // 2
        if k**s >= n:
            b = k
        else:
            a = k
    assert a**s < n <= b**s
    return F(b, scale)


def schedule():
    row = (ROOT / "refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")
    assert row[0] == "fp32_dense" and row[5] == "73231"
    assert C == sorted(C) and len(C) == 2851 and C[-1] == S
    assert all(
        P[i][0] > 1 and len(P[i]) == CELL + 1 and P[i] == sorted(P[i]) for i in range(4)
    )
    assert 171 * 3 % 512 == 1
    assert all(
        FIX[i] == 4816 * (j < 240) + 224 * (80 <= j < 272)
        for i, n in enumerate(N)
        for j in range(sum(N[:i]), sum(N[: i + 1]))
    )
    assert (
        126976 * LO >= 37531648 and XI * 126976 >= 186 and LO + XI * (60 * CELL) <= HI
    )
    assert K * K * 126976**2 >= 9 * 52
    assert SELECT * F(2**32, Q) ** 1024 <= DENSITY
    assert all(F(0) < b < a <= 1 for a, b in itertools.pairwise(GRIDP))
    print(
        "bytes, price steps, cell limit, probability grid",
        row[5],
        len(C),
        CELL,
        len(GRIDP),
    )


def peak():
    cs = [cos_bound(j) for j in range(512)]

    def ray(k, d, phase):
        return cs[(2 * k * d - phase) % 512]

    top = 0
    for d in range(1, 128, 2):
        for phase in range(256):
            a = [ray(k, d, phase) for k in range(128)]
            s = sum(max(map(abs, a[k])) + max(map(abs, a[k + 64])) for k in range(16))
            for j in (1, 2, 3):
                for k in range(16):
                    p, q = a[k + 16 * j], a[k + 64 + 16 * (4 - j)]
                    s += max(abs(p[0] + q[0]), abs(p[1] + q[1]))
                    s += max(abs(p[0] - q[1]), abs(p[1] - q[0]))
            top = max(top, s)
    cosine = 1 - F(22, 7) ** 2 / (2 * 512**2)
    b = ceil((F(8 * top, GRID) / cosine) ** 2)
    assert 32 * CELL <= b <= 64 * CELL
    r = b * b + (64 * CELL - b) ** 2
    assert r <= 64 * PEAK**2 and r > 64 * (PEAK * 999 // 1000) ** 2
    print("single packed frequency cap, spectral cap", b, PEAK)


def law(t, n):
    return [
        sum(
            F(factorial(2 * k) * comb(2 * k, j), factorial(k) * factorial(j)) * t**j
            for j in range(2 * k + 1)
        )
        for k in range(n + 1)
    ]


def multiply(a, b):
    return [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(len(a))]


@cache
def moments():
    cdf = square_cdf(1)
    assert len(cdf) == CELL + 1 and cdf[-1] == 2**512
    counts = [cdf[0]] + [b - a for a, b in itertools.pairwise(cdf)]
    assert sum(j * x for j, x in enumerate(counts)) == 4816 * 2**512
    n = max(ORDERS) // 2
    v = law(F(56, 2 * SIGMA), n)
    z = law(0, n)
    for _ in range(63):
        v = multiply(v, z)
    values = []
    for s in ORDERS:
        r = DENSITY * (16 * SIGMA) ** s * factorial(s // 2) * v[s // 2]
        u = DENSITY * F(sum(j**s * c for j, c in enumerate(counts)), 2**512)
        q = SELECT * prod(range(1, 2 * s, 2))
        values.append((s, r, u, q))
    return values


@cache
def source_bounds():
    out = []
    for p in GRIDP:
        r = min(root(m / p, s) for s, m, _, _ in moments())
        u = min(root(m / p, s) for s, _, m, _ in moments())
        h = min(root(m / p, s, 10**4) for s, _, _, m in moments())
        out.append((min(PEAK, r), min(CELL, u), h))
    assert all(
        a <= b and c <= d and e <= f for (a, c, e), (b, d, f) in itertools.pairwise(out)
    )
    return out


@cache
def wall(i, limit=WALLEND):
    m = M[i]
    b = [(0, 1)] * (limit + 1)
    for x, p in enumerate(P[i]):
        w = m * (p - 1)
        center = 19264 + FIX[i] + m * (x + 1) - 1
        lo = bisect_right(C, 3 * w // 5)
        hi = min(len(C), (limit + 49 + center) // 50 + 1)
        for l in range(lo, hi):
            k = 50 * l - 49 - center
            a, v = 5 * C[l] - 3 * w, 5 * w
            u, y = b[k]
            if a * y > v * u:
                b[k] = (a, v)
    for j in range(1, len(b)):
        a, v = b[j - 1]
        u, y = b[j]
        if a * y > v * u:
            b[j] = (a, v)
    first = next(j for j, (a, v) in enumerate(b) if a)
    assert first == (3322, 3650, 3174, 3173)[i], (i, first)
    return b


@cache
def wcoeff(i):
    a = []
    for k, (num, den) in enumerate(wall(i)):
        if num:
            z = isqrt(isqrt((num * 25000 * 10**32 - 1) // (den * 37))) + 1
            assert (z - 1) ** 4 * den * 37 < num * 25000 * 10**32 <= z**4 * den * 37
            a.append((k, z))
    return a


@cache
def endpoints(i, guard):
    assert 0 <= guard and FULL + guard <= WALLEND
    b = wcoeff(i)
    vals = []
    for t in (LO, HI):
        v = min((k - guard - t) * 10**12 // (2 * z) for k, z in b if k <= FULL + guard)
        vals.append(F(v, 10**4))
    assert vals[0] >= vals[1] > 0
    return tuple(vals)


def budget(segs, h):
    a, b = segs
    return ((HI - h) * a + (h - LO) * b) / (HI - LO)


@cache
def averages(f, n, t, slots):
    assert 0 <= f <= 25 and 0 <= n <= 8 and 0 <= t <= 28 and 0 <= slots <= 110
    out = []
    for r, u, q in source_bounds():
        high = 224 * min(64, (83776 + 3 * 31 * 16 * slots * q) / 126976)
        a = K * (f * PEAK + n * min(PEAK, 8 * high) + t * r)
        b = min(HI, LO + XI * (f * CELL + n * high + t * u))
        out.append((a, b))
    return tuple(out)


@cache
def fee(i, guard, f, n, t, slots, extra=0):
    segs = endpoints(i, guard)
    out = []
    for a, h in averages(f, n, t, slots):
        value = ((a + F(extra, 2)) / budget(segs, h)) ** 4
        out.append(up(value, 10**10))
    return tuple(out)


def charge(guard, share, f, n, t, slots, extra=0):
    exc = SELECT * F(218, 2**289)
    total = 0
    for i, num in enumerate(N):
        costs = fee(i, guard, f, n, t, slots, extra)
        upper = sum(
            (p - q) * max(F(0), x - share)
            for p, q, x in zip(GRIDP, GRIDP[1:], costs[1:])
        )
        total += num * M[i] * P[i][-1] * upper * BETA
    total += 512 * S * GRIDP[-1]
    return ceil(PROB * FACTOR * (total + S * exc))


def check_sets():
    roots = [{0}, {512}, {11, 58, 104, 151}, {11, 58, 104, 151, 197, 244, 337, 663}]
    for r in roots:
        f, n, t = map(max, zip(*source(r, {0})))
        print("root rows, F, high, T1 maxima", sorted(r), f, n, t)
    full = source(range(1024), range(2560))
    assert set(full) == {(25, 8, 27), (24, 8, 28)}
    assert all(sum(x) == 60 for x in full)


def main():
    schedule()
    peak()
    check_sets()
    for k in (0, 27, 54, 81, 109, 162, 240, 480):
        r, u, q = source_bounds()[k]
        print(
            "prefix mass and reached conditional R, U, scalar bounds", GRIDP[k], r, u, q
        )
    for i in range(4):
        print(
            "band onset, normalized secant endpoints",
            i,
            wcoeff(i)[0][0],
            endpoints(i, 0),
            flush=True,
        )
    for data, guards in [
        ((25, 8, 28, 110), [0, 100, 200, 300]),
        ((11, 5, 6, 12), [800, 1000, 1200, 1400, 1500]),
        ((9, 4, 2, 4), [1000, 1200, 1400, 1500, 1600]),
    ]:
        for guard in guards:
            print(
                "F,H,T,slots,guard and ppb at 10% through 100%",
                *data,
                guard,
                *[charge(guard, F(k, 10), *data) for k in range(1, 11)],
                flush=True,
            )


if __name__ == "__main__":
    main()
