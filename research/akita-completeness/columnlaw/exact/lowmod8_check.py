"""Independent checks of lowmod8.cpp and lowfourth8.py (mod8.md, section 4).

    python -B lowmod8_check.py LOWMOD8_BINARY STAGED_DIR > lowmod8_check.log

1. constants  the factors J_a(c) of lowmod8 against exact rational bounds, and the table
              `upper` against exp(-k/1000) at every 100th index.
2. coverage   lowfourth8.completeness_check: with every attenuation 1 the charged mass covers
              (W sum |c|)^4.
3. unit       lowmod8 --unit: the representatives cover every ordered tuple of d rows, so each
              sum is at least d! e_d(w) (the overcount ratio is printed).
4. direct     every one-row and two-row sum recomputed from the signed rows over all ordered
              tuples and all labels, with the bound of equation (1) at the tuple's own site
              positions (no translations, no representatives, no bit planes, no label
              orbits). lowmod8 must never be below it.
5. subsets    random three-row and four-row subsets (any rows): the site counts per residue
              class that the bit-sliced code reports for every label tuple it visits, against a
              direct count; the counts of 3L against the swap; and the per-key sums against a
              plain sum over all 7^d label tuples with the same integer bound.
6. truth      sampled E X^4 under the real law (colex.unrank, 31 fair signs per block)
              against low_fourth_mod8 on pairs with 3 to 5 active blocks.

    python -B lowmod8_check.py LOWMOD8_BINARY STAGED_DIR --survey >> lowmod8_check.log

samples, per history and group (an empty cell, or the number of nonzero coefficients in the
sparser cell), the pairs of mod8/NAME.mod8 with the largest and the median bound (numerical
experiment).
"""
import bisect
import random
import subprocess
import sys
from fractions import Fraction
from math import comb, factorial

from pathlib import Path

import numpy as np

from colex import unrank
from lowfourth8 import (KEYS, MAIN, SPARSE, completeness_check, empty_cell, low_fourth_mod8,
                        parse_mod8)
from lowfourth import low_fourth_mod4

n = 128
K = np.arange(n)
IDX = (K[:, None]-K[None, :]) % n
SIGN = np.where(K[:, None] < K[None, :], -1, 1)
WT = np.where(np.arange(256)//2 % 4 == 0, 1, 2)          # row index 2 t + cell
LOSS = np.array([0, .076, .292, .617, 1.0, .617, .292, .076])
POSITION = np.where(K < 121, .245, np.where(K < 126, .190, 0.0))
CLASS = {1: 0, 7: 0, 3: 1, 5: 1, 2: 2, 6: 2, 4: 3}       # +-1, +-3, +-2, 4
SCALE = 10**12
HERE = Path(__file__).resolve().parent


def rows_of(src, r):
    cells = src[:, [r, r+512], :].astype(np.int64)
    a = cells[:, :, IDX]*SIGN                              # (30, 2, t, s)
    return a.transpose(2, 1, 0, 3).reshape(256, 30, n)      # row 2 t + cell


def live_blocks(src, r):
    return [b for b in range(30) if (src[b, [r, r+512], :] % 8 != 0).any()]


def run(binary, *args):
    out = subprocess.run([binary, *map(str, args)], capture_output=True, text=True, check=True)
    return out.stdout


def exp_upper(x):
    """Rational upper bound of e^x for rational 0 <= x <= 25, by the Taylor series of e^(x/64)."""
    y = Fraction(x)/64
    s, term = Fraction(0), Fraction(1)
    for i in range(1, 30):
        s += term
        term *= y/i
    s += term*2
    return s**64


def exp_lower(x):
    """Rational lower bound of e^x for rational x >= 0: a partial sum of the series of e^(x/64)."""
    y = Fraction(x)/64
    s, term = Fraction(0), Fraction(1)
    for i in range(1, 12):
        s += term
        term *= y/i
    return s**64


def upper_table():
    out, v = [], SCALE*1000
    for _ in range(70001):
        out.append((v+999)//1000)
        v = (v*1000+1000)//1001
    return out


UPPER = upper_table()


def check_constants(binary):
    worst = 0.0
    lines = run(binary, "--constants").splitlines()
    for line in lines:
        a, *factors = map(int, line.split())
        for loss, k in zip((76, 617, 292, 1000), factors):
            need = (exp_upper(Fraction(765*a*loss, 10**6))-1)/a*2**32
            assert k >= need, (a, loss, k, float(need))
            worst = max(worst, float(Fraction(k)/need))
    for k in range(0, 70001, 100):
        assert UPPER[k]*exp_lower(Fraction(k, 1000)) >= SCALE or (UPPER[k] >= 1 and k >= 27632)
    print("constants: J_a(c) >= 2^32 (e^(0.765 a lambda_c) - 1)/a for a = 1..30 and the four"
          " losses, largest ratio %.12f;"
          " upper[k] >= 10^12 e^(-k/1000) at k = 0, 100, ..., 70000" % worst, flush=True)


def check_coverage():
    covered, need = completeness_check()
    assert covered >= need
    print("coverage: mass charged with no attenuation %.6e >= total mass (W m)^4 %.6e"
          % (covered, need), flush=True)


def elementary(w):
    e = [1]+[0]*4
    for x in w:
        for d in range(4, 0, -1):
            e[d] += x*e[d-1]
    return e


def check_unit(binary, staged, name, r):
    line = run(binary, f"{staged}/{name}.source", "--unit", r)
    v = [int(x) for x in line.split()]
    e = elementary(WT.tolist())
    ratios = []
    for key, got in zip(KEYS, v[2:]):
        d = sum(key)
        want = factorial(d)*e[d]*SCALE
        assert got >= want, (name, r, key, got, want)
        ratios.append(got/want)
    print(f"unit {name} pair {r}: every sum >= d! e_d(w); overcount ratio {min(ratios):.4f} to"
          f" {max(ratios):.4f}", flush=True)


def direct(src, r):
    """R(key) for d = 1, 2 over ordered tuples of distinct rows, positional labels."""
    blocks = live_blocks(src, r)
    a = rows_of(src, r)[:, blocks, :].reshape(256, -1)
    coef = np.tile(POSITION, len(blocks))
    mult = np.array([(L*a) % 8 for L in range(1, 8)], dtype=np.int8)     # (7, 256, sites)
    out = {key: 0.0 for key in KEYS if sum(key) <= 2}

    def key_of(classes):
        return tuple(sum(1 for c in classes if c == k) for k in range(4))

    for L in range(1, 8):
        b = np.exp(-(LOSS[mult[L-1]] @ coef))
        c = CLASS[L]
        out[key_of([c])] += float((WT*b).sum())/(1 if c == 3 else 2)
    for i in range(256):
        w = WT[i]*WT.astype(float)
        w[i] = 0.0
        for L1 in range(1, 8):
            v = (mult[L1-1][i][None, None, :]+mult) % 8     # (7, 256, sites)
            b = np.exp(-(LOSS[v] @ coef))                    # (7, 256)
            c1 = CLASS[L1]
            for L2 in range(1, 8):
                c2 = CLASS[L2]
                if c2 < c1:
                    continue
                signed = (c1 != 3)+(c2 != 3)
                out[key_of([c1, c2])] += float((w*b[L2-1]).sum())/2**signed
    return len(blocks), out


def check_direct(binary, staged, name, pairs):
    src = np.fromfile(f"{staged}/{name}.source", dtype=np.int8).reshape(30, 1024, n)
    worst = (0.0, 1e300)
    for r in pairs:
        _, active, got = parse_mod8(run(binary, f"{staged}/{name}.source", r))
        blocks, want = direct(src, r)
        assert blocks == active
        ratios = {}
        for key, value in want.items():
            ratio = (got[key]+1e-12)/(value+1e-12)
            assert ratio >= 1-1e-9, (name, r, key, got[key], value)
            ratios[key] = ratio
        worst = (max(worst[0], max(ratios.values())), min(worst[1], min(ratios.values())))
        print(f"direct {name} pair {r} active {active}: lowmod8/direct",
              " ".join(f"{''.join(map(str, k))}:{want[k]:.3g}x{ratios[k]:.3f}" for k in want),
              flush=True)
    return worst


def bound_py(h, wtot, wmax, active, jensen):
    lam = 76*h[0]+617*h[1]+292*h[2]+1000*h[3]
    e0 = 245*lam//1000
    ea = max(0, e0-765*active)
    plain = wtot*UPPER[min(ea, 70000)]
    u0 = UPPER[min(e0, 70000)]
    spread = sum(x*j for x, j in zip(h, jensen))
    averaged = wtot*u0+((wmax*spread*u0+0xffffffff) >> 32)
    return min(plain, averaged)


def counts(v):
    return (int(np.isin(v, (1, 7)).sum()), int(np.isin(v, (3, 5)).sum()),
            int(np.isin(v, (2, 6)).sum()), int((v == 4).sum()))


def check_subsets(binary, staged, name, pairs, per_pair, seed):
    src = np.fromfile(f"{staged}/{name}.source", dtype=np.int8).reshape(30, 1024, n)
    rng = random.Random(seed)
    labelled = subsets = 0
    for r in pairs:
        blocks = live_blocks(src, r)
        a = rows_of(src, r)[:, blocks, :].reshape(256, -1)
        for _ in range(per_pair):
            d = rng.choice((3, 4))
            rows = rng.sample(range(256), d)
            wtot, wmax = rng.randrange(1, 3000), rng.choice((1, 2, 4, 8, 16))
            out = run(binary, f"{staged}/{name}.source", "--subset", r, wtot, wmax, *rows)
            lines = out.splitlines()
            head = lines[0].split()
            active, jensen = int(head[1]), [int(x) for x in head[3:7]]
            assert active == len(blocks)
            seen = set()
            for line in lines[1:-1]:
                left, right = line.split(":")
                labels = tuple(map(int, left.split()))
                got = tuple(map(int, right.split()))
                v = sum(L*a[i] for L, i in zip(labels, rows)) % 8
                assert counts(v) == got, (name, r, rows, labels, got, counts(v))
                if any(L % 2 for L in labels):
                    v3 = sum(3*L*a[i] for L, i in zip(labels, rows)) % 8
                    h1, h3, h2, h4 = got
                    assert counts(v3) == (h3, h1, h2, h4)
                seen.add(labels)
                labelled += 1
            orbits = {}
            for labels in np.ndindex(*(7,)*d):
                L = tuple(x+1 for x in labels)
                canon = min(tuple((u*x) % 8 for x in L) for u in (1, 3, 5, 7))
                orbits.setdefault(canon, []).append(L)
            assert len(seen) == len(orbits)
            assert {min(tuple((u*x) % 8 for x in L) for u in (1, 3, 5, 7)) for L in seen} == set(orbits)
            acc = {}
            for members in orbits.values():
                for L in members:
                    v = sum(x*a[i] for x, i in zip(L, rows)) % 8
                    key = tuple(sum(1 for x in L if CLASS[x] == c) for c in range(4))
                    acc[key] = acc.get(key, 0)+bound_py(counts(v), wtot, wmax, active, jensen)
            sums = [int(x) for x in lines[-1].split()[1:]]
            mine = [key for key in KEYS if sum(key) == d]
            assert len(sums) == len(mine)
            for key, got in zip(mine, sums):
                f = factorial(key[0])*factorial(key[1])*factorial(key[2])*factorial(key[3])
                den = 2**(key[0]+key[1]+key[2])
                want = -(-acc.get(key, 0)*f//den)
                assert got == want, (name, r, rows, key, got, want)
            subsets += 1
    print(f"subsets {name} pairs {pairs}: {subsets} random subsets of 3 or 4 rows, {labelled}"
          " labelled tuples; every site count, every 3L swap and every per-key sum agree",
          flush=True)


BINOM = [[comb(c, i) for c in range(n+1)] for i in range(32)]


def fast_unrank(rank, k=31, top=n):
    out = [0]*k
    for i in reversed(range(k)):
        col = BINOM[i+1]
        e = bisect.bisect_right(col, rank, 0, top)-1
        rank -= col[e]
        out[i] = e
        top = e
    assert rank == 0
    return out


def check_unrank(rng):
    ranks = [0, 2**98-1]+[rng.getrandbits(98) for _ in range(300)]
    for x in ranks:
        assert fast_unrank(x) == unrank(x)
    print(f"truth sampler: fast unrank equals colex.unrank on {len(ranks)} ranks including 0"
          " and 2^98 - 1", flush=True)


def sample_x(src, r, proposals, seed):
    a = rows_of(src, r).reshape(256, 30*n)
    blocks = [b for b in range(30) if src[b, [r, r+512], :].any()]
    rng = random.Random(seed)
    values = []
    batch = 1000
    for _ in range(0, proposals, batch):
        y = np.zeros((30*n, batch), dtype=np.int64)
        for j in range(batch):
            for b in blocks:
                sites = fast_unrank(rng.getrandbits(98))
                signs = [1 if rng.getrandbits(1) else -1 for _ in sites]
                y[b*n+np.array(sites), j] = signs
        z = a@y
        x = ((z+8) % 16)-8
        values.append((WT[:, None]*(x*x-22+(z & 1))).sum(axis=0))
    X = np.concatenate(values).astype(np.float64)
    return X, float((X**4).mean()), float((X**4).std()/np.sqrt(len(X)))


def pars(staged, name):
    return {int(s.split()[0]): [int(x) for x in s.split()] for s in open(f"{staged}/{name}.par")}


def check_truth(binary, staged, name, r, proposals, seed):
    src = np.fromfile(f"{staged}/{name}.source", dtype=np.int8).reshape(30, 1024, n)
    X, m4, se = sample_x(src, r, proposals, seed)
    line = run(binary, f"{staged}/{name}.source", r)
    par = pars(staged, name)
    q8 = low_fourth_mod8(line, par[r])
    mod4 = [s for s in open(HERE/"mod4"/f"{name}.mod4") if int(s.split()[0]) == r]
    q4 = low_fourth_mod4(mod4[0], par[r]) if mod4 else None
    active = int(line.split()[1])
    assert q8 > m4, (name, r, q8, m4, se)
    print(f"truth {name} pair {r} active {active}: {len(X)} proposals, sampled E X^4 = {m4:.4g}"
          f" +- {se:.2g} (fourth root {m4**.25:.0f}, mean X {X.mean():.0f}); modulo-8 bound"
          f" {q8:.4g} (fourth root {q8**.25:.0f}, ratio {q8/m4:.2f}, {(q8-m4)/se:.0f} standard errors above)"
          + (f"; modulo-4 bound fourth root {q4**.25:.0f}" if q4 else "")
          + f"; ideal {MAIN**.25:.0f}", flush=True)


def survey(staged, proposals=4000):
    """Numerical experiment: per history and group, the pair with the largest modulo-8 bound
    and the pair at its median, sampled against the bound. Groups: an empty cell, else the
    number of nonzero coefficients in the sparser cell (lowfourth8.SPARSE)."""
    print(f"survey ({proposals} proposals per pair; numerical experiment)", flush=True)
    for name in ("single", "scatterEdge", "right"):
        src = np.fromfile(f"{staged}/{name}.source", dtype=np.int8).reshape(30, 1024, n)
        par = pars(staged, name)
        groups = {}
        for line in open(HERE/"mod8"/f"{name}.mod8"):
            r, active, _ = parse_mod8(line)
            fill = min(int((src[:, c, :] != 0).sum()) for c in (r, r+512))
            group = "empty cell" if empty_cell(src, r) else next(
                f"sparser cell {lo}-{hi}" for lo, hi in SPARSE if lo <= fill <= hi)
            groups.setdefault(group, []).append((low_fourth_mod8(line, par[r]), r, active))
        for group in sorted(groups):
            ranked = sorted(groups[group])
            for q8, r, active in sorted({ranked[-1], ranked[len(ranked)//2]}, reverse=True):
                X, m4, se = sample_x(src, r, proposals, 1000+r)
                print(f"survey {name} pair {r} active {active} {group}: bound {q8**.25:.0f},"
                      f" sampled {m4**.25:.0f} (+-{100*se/m4:.0f}% in E X^4), mean X"
                      f" {X.mean():.0f}, centred {((X-X.mean())**4).mean()**.25:.0f}", flush=True)


if __name__ == "__main__":
    binary, staged = sys.argv[1], sys.argv[2]
    if sys.argv[3:] == ["--survey"]:
        survey(staged)
        sys.exit()
    check_constants(binary)
    check_coverage()
    check_unit(binary, staged, "single", 72)
    worst = [check_direct(binary, staged, "single", [368, 72, 300, 26]),
             check_direct(binary, staged, "scatterEdge", [71, 34, 5]),
             check_direct(binary, staged, "right", [112, 100, 31])]
    print("direct: lowmod8/direct ratio from %.4f to %.4f over all keys and pairs"
          % (min(w[1] for w in worst), max(w[0] for w in worst)), flush=True)
    check_subsets(binary, staged, "single", [72, 26], 60, 1)
    check_subsets(binary, staged, "scatterEdge", [34], 60, 2)
    check_subsets(binary, staged, "right", [100], 60, 3)
    check_unrank(random.Random(4))
    for name, r, seed in (("single", 72, 5), ("scatterEdge", 80, 6), ("right", 100, 7),
                          ("right", 112, 8)):
        check_truth(binary, staged, name, r, 20000, seed)
