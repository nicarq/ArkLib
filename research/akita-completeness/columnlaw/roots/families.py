"""Write an admitted root of constant polynomials as `b k s` lines.

A root value v at row b and position p is a field element. Its balanced
base-128 digits d0..d4 go to digit columns k=5p+d, as in moving/points.hpp
rootPartials. Values are decomposed canonically and digit families are checked
to be canonical, so every output is the digit matrix of a full-field root.
The harness models only constant digit polynomials.
Usage: python3 families.py NAME > root
"""
from pathlib import Path
import random
import sys

Q = 2**32-99
HALF = (Q-1)//2
ROWS, POSITIONS = 1024, 512


def balanced(v):
    v %= Q
    if v > HALF:
        v -= Q
    out = []
    for _ in range(5):
        d = (v+64) % 128-64
        out.append(d)
        v = (v-d)//128
    assert v == 0 and all(-64 <= d <= 63 for d in out) and -8 <= out[4] <= 8
    return out


def compose(digits):
    v = sum(d*128**i for i, d in enumerate(digits))
    assert all(-64 <= d <= 63 for d in digits) and -HALF <= v <= HALF
    assert balanced(v) == list(digits)
    return v


def uniform(rng):
    return rng.randrange(Q)


def every(f):
    return {(b, p): f(b, p) for b in range(ROWS) for p in range(POSITIONS)}


def s1_rows_of_root_row(b):
    """S1 rows written by root row b: open0 digits (rows 60-65) and T0 digits."""
    rows = {60+(2816*b+c)//(2048*256) for c in (0, 2815)}
    rows |= {(16768+11*b+l)//256 for l in range(11)}
    return rows


def class_zero(rng, residue):
    """Zero every S1 row congruent to `residue` mod 4, so that T1 row class vanishes."""
    dead_k = {k for k in range(2560) if any(((6*k+i)//256) % 4 == residue for i in range(6))}
    live_b = [b for b in range(ROWS) if all(r % 4 != residue for r in s1_rows_of_root_row(b))]
    digits = {}
    for b in live_b:
        for p in range(POSITIONS):
            d = [0]*5
            for i in range(5):
                if 5*p+i not in dead_k:
                    d[i] = rng.randrange(-64, 64) if i < 4 else rng.randrange(-7, 8)
            digits[b, p] = d
    print("class", residue, "live rows", len(live_b), "live digit columns", 2560-len(dead_k),
          file=sys.stderr)
    return digits


def family(name):
    rng = random.Random("columnlaw/roots/"+name)
    one_row = 511
    values = digits = None
    if name == "zero":
        values = {}
    elif name == "row-one":
        values = {(one_row, p): 1 for p in range(POSITIONS)}
    elif name == "row-field":
        values = {(one_row, p): uniform(rng) for p in range(POSITIONS)}
    elif name == "row-alldigits":
        values = {(one_row, p): compose([1]*5) for p in range(POSITIONS)}
    elif name == "column-one":
        values = {(b, 0): 1 for b in range(ROWS)}
    elif name == "equal-one":
        values = every(lambda b, p: 1)
    elif name == "equal-eight":
        values = every(lambda b, p: 8)
    elif name == "equal-alldigits":
        values = every(lambda b, p: compose([1]*5))
    elif name == "equal-extreme":
        values = every(lambda b, p: compose([-64]*4+[-7]))
    elif name == "equal-mult8":
        values = every(lambda b, p: compose([8]*4+[0]))
    elif name == "mult8":
        digits = {(b, p): [8*rng.randrange(-8, 8) for _ in range(4)]+[0]
                  for b in range(ROWS) for p in range(POSITIONS)}
    elif name == "mult4":
        digits = {(b, p): [4*rng.randrange(-16, 16) for _ in range(4)]+[4*rng.randrange(-1, 2)]
                  for b in range(ROWS) for p in range(POSITIONS)}
    elif name in ("sparse1", "sparse10", "sparse50"):
        density = int(name[6:])/100
        values = {(b, p): 1 for b in range(ROWS) for p in range(POSITIONS) if rng.random() < density}
    elif name == "identical":
        row = [uniform(rng) for _ in range(POSITIONS)]
        values = every(lambda b, p: row[p])
    elif name == "proportional":
        row = [uniform(rng) for _ in range(POSITIONS)]
        scale = [rng.choice((-1, 1, 2, 3)) for _ in range(ROWS)]
        values = every(lambda b, p: scale[b]*row[p])
    elif name == "rank2":
        u = [uniform(rng) for _ in range(POSITIONS)]
        v = [uniform(rng) for _ in range(POSITIONS)]
        a = [rng.randrange(-2, 3) for _ in range(ROWS)]
        c = [rng.randrange(-2, 3) for _ in range(ROWS)]
        values = every(lambda b, p: a[b]*u[p]+c[b]*v[p])
    elif name == "few-field":
        live = rng.sample(range(ROWS), 8)
        values = {(b, p): uniform(rng) for b in live for p in range(POSITIONS)}
    elif name == "few-extreme":
        live = rng.sample(range(ROWS), 8)
        values = {(b, p): compose([-64]*4+[-7]) for b in live for p in range(POSITIONS)}
    elif name == "dense-field":
        values = every(lambda b, p: uniform(rng))
    elif name in ("scatter6", "scatter56"):
        sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"moving"))
        from root import placement
        values = {(b, k//5): 0 for b, k, _ in placement(37, int(name[7:]))}
        digits = {key: [0]*5 for key in values}
        for b, k, s in placement(37, int(name[7:])):
            digits[b, k//5][k % 5] = s
    elif name in ("classzero0", "classzero1", "classzero2", "classzero3"):
        digits = class_zero(rng, int(name[-1]))
    else:
        raise ValueError(name)
    if digits is None:
        digits = {key: balanced(v) for key, v in values.items()}
    lines = []
    for (b, p), ds in sorted(digits.items()):
        compose(ds)
        lines.extend(f"{b} {5*p+i} {d}\n" for i, d in enumerate(ds) if d)
    return lines


if __name__ == "__main__":
    out = family(sys.argv[1])
    sys.stdout.writelines(out)
    print(sys.argv[1], len(out), "nonzero digit entries", file=sys.stderr)
