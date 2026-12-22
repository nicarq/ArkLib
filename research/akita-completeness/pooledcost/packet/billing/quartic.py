from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import ceil, comb
from pathlib import Path

from chunks import BAD, DENSITY, channel, layers, mixed
from parity import kraw
from quarter2 import mul
from span import deg, dist, profile


def entries():
    for k in range(16):
        for i in (4 * k, 4 * k + 64):
            yield ((i, 1),)
        for j in range(1, 4):
            a = 4 * k + j
            b = 4 * k + 64 + 4 - j
            for s in (-1, 1):
                yield ((a, s), (b, 1))


def pattern(tag):
    bins = defaultdict(list)
    for i, c in tag:
        t, l = divmod(i, 16)
        if c % 4:
            bins[l].append((t, (c + 1) % 4 - 1))
    out = tuple(sorted(tuple(sorted(x)) for x in bins.values()))
    return out


def patterns(n):
    assert n in (1, 2)
    sig = Counter()
    words = list(entries())
    assert len(words) == 128
    for e in product(words, repeat=n):
        for s in product((-1, 1), repeat=n - 1):
            coeff = Counter()
            for w, a in zip(e, (1, *s), strict=True):
                for i, c in w:
                    coeff[i] += a * c
            sig[pattern(coeff.items())] += 1
    assert sum(sig.values()) == 128**n * 2 ** (n - 1)
    print("profiles", len(sig), sum(sig.values()))
    return sig


@cache
def error(n, k):
    return max(0, -min(kraw(n, k, i) for i in range(24)))


import json
import subprocess

assert __debug__
STARTS = tuple(range(0, 128, 8))


def mask(n, s):
    return sum(2 ** (g + 7) for g in range(-7, 16) if (s - g) % 128 < n)


BASE = tuple((n, k) for n, k in layers() if n >= 100)
MASKS = sorted({mask(n, s) for n, k in BASE for s in STARTS})


def evaluate(words):
    with open("project.in", "w") as f:
        print(len(words), len(MASKS), *MASKS, file=f)
        for w in words:
            print(len(w), file=f)
            for p in w:
                print(*(dict(p).get(j, 0) for j in range(8)), file=f)
    with open("project.in") as f, open("project.out", "w") as g:
        subprocess.run(["./quartic"], stdin=f, stdout=g, check=True)
    with open("project.out") as f:
        for i, w in enumerate(words):
            grid = {}
            for m in MASKS:
                j, h, *row = map(int, next(f).split())
                assert (i, m) == (j, h)
                assert len(row) == 1 + m.bit_count() and row[0] == 2 ** (16 * len(w))
                assert all(
                    abs(v) <= row[0] * comb(m.bit_count(), j) for j, v in enumerate(row)
                )
                grid[m] = row
            yield w, grid
        assert not f.read()


def main():
    cases = {q: patterns(q) for q in (1, 2)}
    words = sorted(set().union(*cases.values()))
    checks = {q: Counter() for q in cases}
    extra = sum(comb(n, k) for n, k in layers() if n < 100)
    for w, grid in evaluate(words):
        den = 2 ** (16 * len(w))
        for s in STARTS:
            a = extra * den
            for n, k in BASE:
                h = mask(n, s)
                z = sum(
                    x * comb(n - h.bit_count(), k - j) for j, x in enumerate(grid[h])
                )
                a += min(den * comb(n, k), z + 2 * den * error(n, k))
            assert 0 <= a <= den * 2**98
            for q in cases:
                checks[q][s] += cases[q][w] * a * (2**64 // den)
    mass = {}
    for q, costs in checks.items():
        row = {
            s: min(
                Q(1),
                Q(costs[s], 2 ** (64 + 98) * sum(cases[q].values())) * DENSITY + BAD,
            )
            for s in STARTS
        }
        print("power", q, "masks", len(MASKS), "patterns", len(words))
        print([ceil(10**9 * row[s]) for s in STARTS])
        print("mean", float(sum(row.values()) / 16), "max", float(max(row.values())))
        mass[q] = [ceil(10**9 * row[s]) for s in STARTS]
    Path("single.json").write_text(json.dumps(mass))


def collect():
    singles = json.loads(Path("single.json").read_text())
    slots = dist()
    m1 = []
    m2 = []
    for r in range(13):
        a = b = 0
        for (g, v), z in slots.items():
            if not z[r]:
                continue
            if not g:
                a += z[r]
                b += z[r]
            else:
                u = deg(g & -g)
                a += min(profile(u, v, deg(g)), channel(0, u, v)) * z[r]
                b += min(mixed(u, v)[1], channel(0, u, v)) * z[r]
        m1.append(str(Q(a, 128**r)))
        m2.append(str(Q(b, 128**r)))
    old = json.loads(Path("counts.json").read_text())
    assert all(max(Q(x), Q(y)) == Q(z) for x, y, z in zip(m1, m2, old[0], strict=True))
    caps = []
    for r in (1, 2):
        two, six = mul(r)
        row = [max(singles[str(r)]), ceil(two * 10**9), ceil(six * 10**9)]
        caps.append(row)
        print("prices", r, *row)
    vals = []
    for k, m in enumerate((m1, m2, old[1])):
        z = m + [str(Q(caps[r][k], 10**9)) for r in (0, 1)]
        assert len(z) == 15
        vals.append(z)
    Path("moments.json").write_text(json.dumps(vals))


if __name__ == "__main__":
    main()
    collect()
