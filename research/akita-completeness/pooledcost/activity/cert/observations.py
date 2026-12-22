import os
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, pairwise
from math import ceil, comb, factorial, floor, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = Path(os.environ["SRC"])
sys.path.insert(0, str(SRC / "pooledcost" / "dependent"))
from powers import running
from powers import uniform as primitive

sys.path.pop(0)
from activity import raw_moments
from binary_low import code, packed_rank
from eight import grid as exact_energy_histogram
from event_lists import carried, full
from offers import CHARGES, COUNTS, g
from separation import PARTS, response
from singlelow import parts, weighted

import shifts
from middlepartial.low_projection import repeated
from shifts import ONE, ZERO, Marginal, U, book, cells, distinct, multiply, t

sys.path.insert(0, str(SRC / "earlierenergy"))
import dense_e1

sys.path.pop(0)
os.chdir(HERE)

__all__ = [
    "BASE",
    "CHARGES",
    "FRAC",
    "ONE",
    "ORD",
    "PARTS",
    "SHELLS",
    "SPECIAL",
    "SRC",
    "TAU",
    "TRANSFER",
    "WEIGHT",
    "WIDE",
    "ZERO",
    "Marginal",
    "Q",
    "U",
    "atom",
    "band",
    "book",
    "carried",
    "cells",
    "code",
    "cols",
    "delta",
    "dense_e1",
    "dev",
    "distinct",
    "full",
    "g",
    "grid",
    "grid_conditional",
    "harmonics2",
    "histogram",
    "icross",
    "inflection",
    "lane_cost",
    "lane_density",
    "lcoeff",
    "lowdigit",
    "mass",
    "mixup",
    "multiply",
    "parts",
    "phase_average",
    "positions",
    "probabilities",
    "pure",
    "rates",
    "ratio",
    "raw_moments",
    "reference",
    "remainder2",
    "rr",
    "sharper",
    "shifts",
    "sin",
    "t",
    "target",
    "types",
    "uniform",
    "upper",
    "valuations",
]

histogram = cache(exact_energy_histogram)
uniform = cache(primitive)
Q = 2**32 - 99
TAU = F(201, 200)
TRANSFER = F(251, 250)
assert F(2**32, Q) ** 1024 * TRANSFER < TAU
SCALE = 2**150
BASE = 2**44
WIDE = os.environ.get("LIMIT47") == "1"
SPECIAL = os.environ.get("EXTRA29") == "1"
if SPECIAL:
    COUNTS = (80, 136, 32, 240, 24)
WEIGHT = sum(c * ct for c, ct in zip(CHARGES, COUNTS))
ORD = sum(c * ct for c, ct in zip(CHARGES[:2], COUNTS[:2]))
FRAC = F(ORD, WEIGHT)


def rr(x, d=6):
    if not x:
        return F(0)
    v = t.root(x, d, 10**5)
    assert v**d >= x >= 0
    return v


def inflection():
    for x, y, beta in PARTS:
        if response(x) >= 1:
            z = y + (1 - response(y)) / beta
            assert response(z) == 1
            return z


def upper(x):
    return F(ceil(x * SCALE), SCALE)


def ceil_sqrt(t):
    return isqrt(t - 1) + 1 if t else 0


@cache
def cosines():
    u = 2**7400
    x = y = 0
    for _ in range(11):
        x, y = (isqrt((u + x) * u // 2), ceil_sqrt(((u + y) * u + 1) // 2))
    a = [(u, u), (x, y)]
    for k in range(2, 2049):
        c, d = a[-1]
        e, f = a[-2]
        a.append((2 * min(c * x, c * y) // u - f, -(-2 * max(d * x, d * y) // u) - e))
    assert a[2048][0] <= 0 <= a[2048][1]
    return tuple(
        ((F(l * SCALE // u, SCALE), F(-(-h * SCALE // u), SCALE)) for l, h in a)
    )


def sin(t):
    t %= 8192
    k = min(t, 8192 - t)
    return cosines()[abs(k - 2048)]


def slots(c):
    return {
        (16768 + 11 * i + u) // 256: (i, u)
        for i in range(1024)
        for u in range(11)
        if (16768 + 11 * i + u) % 256 == c
    }


@cache
def cols(c):
    a = slots(c)
    assert len(a) == 44 and len({i for i, _ in a.values()}) == 44
    return a


@cache
def match(c, t):
    a, b = (cols(c), cols(t))
    common = []
    for r in a.keys() & b.keys():
        i, u = a[r]
        j, v = b[r]
        if i != j:
            continue
        x = {k // 11 for k in range(8 * u, 8 * u + 8)}
        y = {k // 11 for k in range(8 * v, 8 * v + 8)}
        if x.isdisjoint(y):
            common.append(i)
    return tuple(sorted(common))


def positions(p):
    q = (p - 171) % 512 + 512 * (p // 512)
    o = []
    for b in range(12):
        z = p + 1024 * b
        if z // 16 % 3:
            continue
        c, t = (z // 48, (q + 1024 * b) // 48)
        d = (q // 16 + 64 * b) % 3
        m = match(c, t)
        assert t - c in (-4, 7) and len(m) == (28 if p % 512 >= 171 else 16)
        o.append((c, t, d, m))
    assert len(o) == 4 and len({(c - t, d) for c, t, d, m in o}) == 1
    assert len({i for _, _, _, m in o for i in m}) == 4 * len(m)
    return o


def band(j):
    if j < 80:
        return 0
    if 96 <= j < 112 or SPECIAL and 232 <= j < 240:
        return 4
    if j < 240:
        return 1
    if j < 272:
        return 2
    return 3


@cache
def types(missing):
    table = Counter()
    for j in range(512):
        d0 = band(j)
        for p in [171 * j % 512, 171 * j % 512 + 512]:
            _c, _t, d, m = positions(p)[0]
            h = len(m) - missing // 3
            h = min(h, 28)
            table[d, h, d0 < 2] += CHARGES[d0]
    assert sum(table.values()) == 2 * sum((c * l for c, l in zip(CHARGES, COUNTS)))
    return table


def probabilities(steps=10, end=15):
    return [
        F(steps - j, steps * 2**k) for k in range(end) for j in range((steps + 1) // 2)
    ]


def layers():
    w = 2**98
    for k in range(31, 0, -1):
        if not w:
            break
        n = max(i for i in range(k, 129) if comb(i, k) <= w)
        yield (n, k, F(comb(n, k), 2**98))
        w -= comb(n, k)
    assert not w


SHELLS = tuple(layers())


@cache
def special(pair):
    a = [1]
    for n in [2] * 16 + [4] * 16 + [1] * 32 if pair else [2] * 48:
        b = [comb(n, j) if n == 1 or not j % 2 else 0 for j in range(n + 1)]
        c = [0] * (len(a) + n)
        for j, x in enumerate(a):
            for k, y in enumerate(b):
                c[j + k] += x * y
        a = c
    assert sum(a) == (2**96 if pair else 2**48)
    return tuple(a)


@cache
def given(N, q):
    return tuple(comb(2 * j, j) * comb(N - 2 * j, q - j) for j in range(q + 1))


@cache
def collision(N, q, v, k, r):
    if v < 2:
        return F(1, comb(N, q) * (2**q if v == 0 else 1))
    u = given(N, q)
    if v == 2:
        a = code(128, r)
    elif k == 1:
        a = special(False)
    elif k == 2 and r == 64:
        a = special(True)
    else:
        m = 128 - packed_rank(r)
        if not all((x >= y for x, y in pairwise(u))):
            return F(1)
        return min(
            1,
            F(
                sum(comb(m, i) * u[(i + 1) // 2] for i in range(2 * q + 1)),
                comb(N, q) ** 2,
            ),
        )
    return min(1, F(sum((a[2 * j] * z for j, z in enumerate(u))), comb(N, q) ** 2))


@cache
def cost(q, v, k, r):
    if v < 2 and (k, r) != (0, 0):
        return cost(q, v, 0, 0)
    return upper(
        sum(
            (
                w
                * (collision(n - k0 + q, q, v, k, r) if k0 >= q and n - k0 >= q else 1)
                for n, k0, w in SHELLS
            )
        )
    )


@cache
def orders(v, k):
    for r in range(1, 129):
        b = code(128, 128 - r)[k] - code(128, 129 - r)[k]
        if b:
            yield (r, F(b * factorial(k), 96**k))


@cache
def valuations(v, k):
    if v < 2:
        return ((0, F(1)),)
    return tuple(orders(v, k))


@cache
def grid_conditional(a, d):
    w = [x * x for x in range(-8, 8) if x % 4 == a]
    mu = F(sum(w), 4)
    return sum((x - mu) ** d for x in w) / 4


@cache
def lowdigit(v, x):
    shift = (5, -1, -3, -1)[x % 4]
    if v == "A":
        return (4, 0, -4, 0)[x % 4]
    if v == "lead":
        return 2 * x * x - 43 - shift
    if v == "res":
        return shift
    if v in ("e2", "e3"):
        r = int(v[1])
        return 2 * (
            grid_conditional(x % 4, r)
            - sum(grid_conditional(a, r) for a in range(4)) / 4
        )
    if v == "parity":
        return -1 if x % 2 else 1
    if v == "main":
        return 2 * x * x - 43 - lowdigit("parity", x)
    assert v == "all"
    return 2 * x * x - 43


@cache
def reference(v):
    return weighted(
        [F(sum(lowdigit(v, x) ** d for x in range(-8, 8)), 16 * 2**d) for d in range(7)]
    )


@cache
def lcoeff(v, d):
    x = []
    for k in range(16):
        z = [
            sorted(lowdigit(v, i) ** d * c for c in book.cos_bound(32 * i * k))
            for i in range(-8, 8)
        ]
        y = upper(F(max(map(abs, map(sum, zip(*z)))), book.GRID * 16 * 2**d))
        if v == "main" and d == 1 and (k == 8) or (v == "parity" and k != 8 * (d % 2)):
            assert y <= F(1, SCALE)
            y = 0
        x.append(y)
    return x


@cache
def mass(v, n):
    out = [[F() for _ in range(n + 1)] for __ in range(4)]
    for split in parts(n, n):
        den = prod(factorial(r) for r in split) * prod(
            factorial(split.count(r)) for r in set(split)
        )
        size = factorial(n) // den * prod(32 + 96 * 2**r for r in split)
        assert factorial(n) % den == 0
        for w in range(4):
            p = [F(1)]
            for r in split:
                co = lcoeff(v, r)
                a, b = (sum(co[:: 2 ** (w + 1)]), sum(co[2**w :: 2 ** (w + 1)]))
                p = [x * a + y * b for x, y in zip(p + [0], [0] + p)]
            for k, x in enumerate(p):
                if k:
                    out[w][k] += x * size
    return tuple(tuple(upper(x) for x in row) for row in out)


@cache
def pure(v, r):
    return (
        sum(
            (
                x * repeated(w, k, 1)
                for w, row in enumerate(mass(v, r))
                for k, x in enumerate(row)
                if k and x
            )
        )
        * 2**r
    )


def interval_product(i, j):
    z = [u * v for u in i for v in j]
    return (min(z), max(z))


def abs_sum(x):
    return max(map(abs, map(sum, zip(*x))))


def target(k):
    a = [-2611, 665, -306, 180, -123, 92, -74, 64, -58, 55, -56, 60]
    return tuple(F(x, 100) for x in a[:k])


@cache
def harmonics2(terms):
    out = [[0] * 7 for _ in range(65)]
    labels = {j: x / 2 for i, x in enumerate(terms, 1) for j in (i, -i)}
    old = {0: F(1)}
    for r in range(7):
        for k, v in old.items():
            out[abs(k)][r] += ceil(abs(v) * U / factorial(r))
            if k == 0:
                assert v >= 0
            if abs(k) in (1, 3):
                assert v <= 0
        q = defaultdict(F)
        for i, x in old.items():
            for j, y in labels.items():
                q[i + j] += x * y
        old = q
    return tuple(map(tuple, out))


@cache
def remainder2(a):
    z = []
    sc = 2**70
    for i in range(256):
        x = ((i + 8) // 16 + 8) % 16 - 8
        g = F(2 * x * x - 43, 2)
        lo, hi = map(
            sum,
            zip(
                *(
                    sorted(
                        F(-c, book.GRID) * y for c in book.cos_bound((2 * i + 1) * j)
                    )
                    for j, y in enumerate(a, 1)
                )
            ),
        )
        z.append((floor((g + lo) * sc), ceil((g + hi) * sc)))
    assert z == z[::-1]
    out = [[0] * 7 for k in range(65)]
    out[0][0] = U
    vals = [(1, 1)] * 256
    for r in range(1, 7):
        vals = [interval_product(x, y) for x, y in zip(vals, z)]
        for k in range(128):
            if k == 0 and r == 1:
                continue
            s = abs_sum(
                [
                    interval_product(x, book.cos_bound(k * (2 * i + 1)))
                    for i, x in enumerate(vals)
                ]
            )
            out[min(k, 128 - k)][r] += book.up(
                s * (1 if k == 0 else 2) * U, 256 * book.GRID * sc**r * factorial(r)
            )
    return tuple(map(tuple, out))


@cache
def ratio(q, f):
    return upper(f ** (4 * q))


@cache
def exact_width(d, k):
    n = 16 ** (d + 1)
    total = 0
    for j in range(n):
        a = sin(256 * k - 4096 * j)[1] / (16 * sin(16 * k - 256 * j)[0])
        if j == 0:
            b = 1
        elif j % 16 == 0:
            b = 0
        else:
            b = sin(256 * j)[1] / (16**d * sin(j * (4096 // n))[0])
        assert 0 <= a <= F(1001, 1000) and 0 <= b <= F(1001, 1000)
        total += upper(a * b)
    return F(ceil(1000 * total), 1000)


@cache
def direct_atom(h, k):
    den = {2: 1, 4: 1, 8: 2**16, 16: 2**144}[k]
    return F(ceil(min(F(1), 2**6 * den * uniform(h, k)) * 2**320), 2**320)


@cache
def atom(h, k):
    return min(
        [direct_atom(h, k)]
        + [t.root(direct_atom(j, k) ** h, j, 2**320) for j in range(h + 1, 15)]
    )


@cache
def atom_hi(h, k):
    return max(atom(h, v) for v in (4, 8, 16) if v <= k)


@cache
def shell2(v, k, r, f, h):
    if v == 0 and k != 0:
        return shell2(v, 0, 0, f, h)
    out = [F(1)]
    a = atom(h, 2)
    b = atom_hi(h, 16 >> v) if v <= 2 else 0
    for q in range(1, 20):
        c = cost(q, v, k, r)
        support = cost(q, v + 1, k, r) if v < 2 else 1
        l = ratio(q, f)
        out.append(c + support * min(F(1), a * l) + b * l)
    if v == 0:
        from pivot_cost import discount

        out += [cost(q, 0, 0, 0) + discount(h, q, f) for q in range(1, 20)]
    return min(out)


@cache
def c2(v, k, f, h):
    if v == 0 and k != 0:
        return c2(v, 0, f, h)
    pairs = (
        tuple(
            (r, F(y * factorial(k), 96**k))
            for r in range(1, 129)
            if (y := (code(128, 128 - r)[k] - code(128, 129 - r)[k]))
        )
        if v == 1
        else valuations(v, k)
    )
    a = sorted([(shell2(v, k, r, f, h), p) for r, p in pairs], reverse=True)
    p = F(1)
    C = F()
    for x, y in a:
        z = min(p, y)
        p -= z
        C += z * x
        if not p:
            break
    return upper(C)


@cache
def cx(v, r, f, h):
    return (
        sum(
            (
                x * c2(w, k, f, h)
                for w, row in enumerate(mass(v, r))
                for k, x in enumerate(row)
                if k and x
            )
        )
        * 2**r
    )


@cache
def bill2(v, r, s, h, d, a):
    val = F()
    for subset in combinations_with_replacement(range(1, len(a) + 1), s):
        w = factorial(s) // prod(factorial(subset.count(k)) for k in set(subset))
        f = prod(exact_width(d, k) for k in subset)
        x = cx(v, r, f, h)
        val += x * w * prod(abs(a[k - 1]) for k in subset)
    return val * 448**s


@cache
def dev(v, r, h, d, a):
    return TAU * sum(comb(r, i) * bill2(v, i, r - i, h, d, a) for i in range(1, r))


def grid(r, p, v):
    return rr(2**r * reference(v)[r] + rr(TAU / p, 2) * pure(v, r), r)


@cache
def rates(p, s):
    return rr(TAU / p, s)


@cache
def sharper(v, r, H, D, d, a):
    worst = F()
    for h in range(H - D // 3, H + 1):
        other = max(h, 4 * H - D - 3 * h)
        t = rr(dev(v, r, h, d, a) * dev(v, r, other, d, a), 2)
        worst = max(worst, t)
    return worst


@cache
def address_counts():
    counts = defaultdict(Counter)
    for p in range(1024):
        a = positions(p)
        d, H = (a[0][2], len(a[0][3]))
        j = 3 * p % 512
        wt = CHARGES[band(j)]
        for _, _, _, m in a:
            for i in m:
                counts[H, d][i] += wt
    tab = types(0)
    for (H, d), vals in counts.items():
        assert sum(vals.values()) == 4 * H * sum(
            (z for (l, h, o), z in tab.items() if h == H and l == d)
        )
    return counts


@cache
def totals(H, d, D):
    wt = sum((z for (l, h, o), z in types(0).items() if h == H and l == d))
    s = sum(sorted(address_counts()[H, d].values(), reverse=True)[: 47 if WIDE else 43])
    return (wt, min(F(D), F(s, wt)))


@cache
def convex(v, r, H, D, d, a):
    u = [sharper(v, r, H, x, d, a) for x in range(D + 1)]
    w, avg = totals(H, d, D)
    assert avg <= D
    z = max(u[j] for j in range(floor(avg) + 1))
    for i in range(ceil(avg)):
        for j in range(ceil(avg), D + 1):
            z = max(z, (u[i] * (j - avg) + u[j] * (avg - i)) / (j - i))
    return w * z


@cache
def mixup(v, p, D, a):
    assert D >= 1

    def err(r):
        return sum((convex(v, r, H, D, d, a) for H, d in address_counts())) / (
            WEIGHT * 2
        )

    return tuple([0] + [rr(TAU / p, 2) * pure(v, r) + err(r) / p for r in range(1, 7)])


@cache
def lane_cost(k):
    assert 128 % k == 0
    p = book.digit_phi()
    return max(
        F(sum(p[(x - y * (128 // k)) % 128] for y in range(k)), U) for x in range(128)
    )


@cache
def lane_density(t):
    if t < 3:
        return 2**144
    return running(8, t) ** 112 * running(4, t) ** 16


@cache
def delta(h):
    layers = []
    for k in (2, 4, 8):
        layers.append(atom(h, k) * lane_cost(k) ** 128)
    for r in range(1, 17):
        u = 2**6 * uniform(h, 16) * lane_density(r)
        sub = []
        for mode in [0, 2, 4, 8]:
            b = 1 if not mode else lane_cost(mode)
            lane = u if not mode else min(u, atom(h, mode))
            sub.append(lane * b ** (8 * (16 - r)))
        layers.append(
            comb(16, r)
            * lane_cost(16) ** (8 * r)
            * min(u * lane_cost(8) ** (8 * (16 - r)), sum(sub))
        )
    z = sum(layers)
    return (z, layers)


@cache
def phase_average(a, b, n, bits):
    if isinstance(bits, tuple):
        both = prod(phase_average(a, b, n, k) for k in bits)
        return ceil_sqrt(both)
    if bits >= 0:
        return shifts.averaged_bound(a, b, n, bits)
    joint = F(a * b, U * U) ** n
    return int(t.root(joint + F(1, 2 ** (-bits)), n, U) * U)


@cache
def iprice(h):
    return max(
        min(t.root(direct_atom(j, k) ** h, j, 2**160) for j in range(h, max(17, h + 1)))
        for k in (2, 4, 8, 16)
    )


@cache
def icx(v, r, h):
    from pivot_cost import isolated_error

    a = min(iprice(h), isolated_error(h))
    return (
        sum(
            (
                x * (a + repeated(w, k, 2))
                for w, row in enumerate(mass(v, r))
                for k, x in enumerate(row)
                if k and x
            )
        )
        * 2**r
    )


@cache
def icross(v, r, h, a):
    z = (
        sum(map(abs, a))
        if a
        else F(sum(row[1] for row in shifts.middle_transform()), U)
    )
    return TAU * sum(
        comb(r, i) * icx(v, i, h) * (448 * z) ** (r - i) for i in range(1, r)
    )
