from fractions import Fraction as F
from collections import Counter
from math import ceil
from itertools import product
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE / "side"))
from fixed_parity import curves
from sparse_profile import summary

MASS = 10**9
Q = 2**32 - 99
S = 512 * 10**9
BANDS = (80, 160, 32, 240)
COPIES = (5, 4, 5, 5)
BITS = (0, 224, 224, 0)
LINE = 10**6


def up(x, d):
    return -(-x // d)


def envelope(lines):
    hull = []
    for a, b in sorted(set(lines), key=lambda z: (-z[0], z[1])):
        assert a >= 0 and b >= 0
        if hull and hull[-1][1] == a:
            continue
        while hull:
            x, s, v = hull[-1]
            p = F(b - v, LINE * (s - a))
            if p > x:
                break
            hull.pop()
        hull.append((p if hull else F(0), a, b))
    assert hull[0][2] == 0
    return tuple((ceil(p * MASS), a) for p, a, b in hull if p < 1)


def combine(*shapes):
    steps = Counter()
    for s in shapes:
        v = 0
        for p, a in s:
            steps[p] += a - v
            v = a
    total = 0
    last = 0
    atoms = []
    for p in sorted(steps):
        if p:
            atoms.append((p - last, total))
        total += steps[p]
        last = p
    if last < MASS:
        atoms.append((MASS - last, total))
    assert min(p for p, _ in atoms) > 0 and sum(p for p, v in atoms) == MASS
    return atoms


def centered(mu, cap, sigma, k=0):
    lines = [(cap, 0), (0, mu * LINE)]
    a = 8
    while a < cap + sigma:
        b = up(sigma * sigma * LINE, 4 * a)
        lines.append((max(0, mu + a - b // LINE), b))
        if k:
            lines.append((mu + a, up(27 * k**4 * LINE, 256 * a**3)))
        a = up(13 * a, 10)
    return envelope(lines)


def middle():
    knots = list(map(int, (BASE / "middle/hinges.txt").read_text().split()))
    assert len(knots) == 32
    return envelope([(896 * t, 224 * b) for t, b in enumerate(knots + [0])])


def high_profiles():
    return {
        (d, w): centered(296 + up(1286 * u, 10**6), 28672, s, k)
        for d, w, u, _, k, s in summary()
    }


def low_profiles(group=8):
    tab = curves()
    for lo in range(0, 129, group):
        hi = min(129, lo + group)
        yield (
            lo,
            hi,
            envelope(
                [
                    (224 * i * i, ceil(max(row[lo:hi]) * LINE))
                    for i, row in enumerate(tab)
                ]
            ),
        )


def guides(c, n=3456):
    g = c[:2]
    for y in c[2:]:
        g.append(max(y, 2 * g[-1] - g[-2]))
    while len(g) < n + 290:
        g.append(2 * g[-1] - g[-2])
    assert g == sorted(g)
    grid = Counter(56 * sum(d * d for d in x) for x in product(range(-8, 8), repeat=4))

    def chance(j, e):
        k, r = divmod(e + 49, 50)
        return (50 - r) * g[j + k] + r * g[j + k + 1]

    basic = [up(chance(j, 0), 50) for j in range(n)]
    den = 100 * Q**4 * 16**4
    opened = [
        up(
            2**129 * sum(w * chance(j, e) for e, w in grid.items())
            + 9 * Q**2 * 16**4 * chance(j, 14336),
            den,
        )
        for j in range(n)
    ]
    return opened, basic


def layouts():
    assert 3 * 171 % 512 == 1
    physical = [
        (171 * j % 512 // 16, 171 * (j - 2) % 512, i)
        for i, left, right in [(0, 0, 80), (1, 80, 240), (2, 240, 272), (3, 272, 512)]
        for j in range(left, right)
    ]
    for full in [False, True]:
        for A in product((-1, 0, 4), repeat=4):
            selected = [r + a for r, a in enumerate(A) if a >= 0]
            if not selected:
                continue
            d = len(selected)
            if d == 1 and full:
                if selected[0] >= 4:
                    continue
                selected.append(selected[0] + 4)
            windows = {(28 + 8 * r + t) % 64 for r in selected for t in range(8)}
            residues = {r % 4 for r in selected}
            assert len(residues) == d
            bands = Counter(
                (x, (p + 64) // 128 % 4 in residues, band) for x, p, band in physical
            )
            for i in range(64):
                single = {(33 * i + 3 * u) % 64 for u in range(11)}
                marked = single | windows
                for f in [153] if full else [152, 153]:
                    early = {3 * c % 64 for c in range(f, f + 32)}
                    hist = Counter()
                    for (x, w, band), n in bands.items():
                        pair = {x, x + 32}
                        hits = len(pair & marked)
                        kind = 1 if full else (2 if x == 8 else 0)
                        if pair & marked & early:
                            kind = -1
                        hist[(d, w, band, hits, kind)] += n
                    yield (full, d, tuple(selected), i, f), hist
