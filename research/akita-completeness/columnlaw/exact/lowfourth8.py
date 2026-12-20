"""Low-digit fourth moment from the modulo-8 subset sums of lowmod8.cpp (mod8.md).

    low_fourth_mod8(mod8_line, par_row) -> integer q with E X^4 <= q

mod8_line: one output line of lowmod8 (r, a, 69 sums scaled by 10^12).
par_row:   the pair's line of NAME.par; only its pair index is used, to check the pairing.

X^4 is expanded over four slots (row, frequency kappa in 1..7 on the row's parity grid). Slots
on the same row add their frequencies to the row's aggregate A, taken modulo 8. Its label is
0, +-1, +-3, +-2 or 4. Tuples whose labels are all 0 give the independent uniform value, at
most 3 (420 W2)^2 (powers/argument.md). Every other tuple is charged
  * WPOW[m] mu_m(0) for each row of label 0 holding m slots (summed over all rows),
  * 2^(m-1) mu_m(c) for each row of nonzero label c holding m slots,
  * R(n1, n3, n2, n4) of lowmod8 for the rows of nonzero label.
mu_m(c) is the larger over the two parity grids of the sum of prod |c(kappa_j)| over
(kappa_1..kappa_m) in {1..7}^m whose sum lies in c. `error` sums over the 15 set partitions
of the four slots and all label assignments.

    low_fourth_zero_cell(cell_line) -> integer q with E X^4 <= q when cell r + 512 is all zero

cell_line: one output line of `lowmod8 --cell 0` (the sums over the 128 rows of cell r). The
rows of the all-zero cell have z = 0 on every proposal, so X = -4928 + Y with Y the proxy of
cell r alone, and ||X||_4 <= 4928 + ||Y||_4. E Y^4 is bounded as above with the row sums of
one cell: WPOW halved, main term 3 (420 * 416)^2 (mod8.md section 8).

    python -B lowfourth8.py                      masses and the coverage check
    python -B lowfourth8.py --table STAGED NAME...   fourth roots by active blocks (mod8.md)
"""
import sys
from itertools import product
from pathlib import Path

import numpy as np

from lowfourth import MARGIN, PARTITIONS, SCALE, W, W2, WPOW, grid_coefficients, low_fourth_mod4

HERE = Path(__file__).resolve().parent

LABELS = ("0", "1", "3", "2", "4")
RESIDUES = {"0": (0,), "1": (1, 7), "3": (3, 5), "2": (2, 6), "4": (4,)}
MAIN = 3*(420*W2)**2
CELL_WPOW = {m: v//2 for m, v in WPOW.items()}
CELL_MAIN = 3*(420*CELL_WPOW[2])**2
ZERO_CELL_CONSTANT = 22*CELL_WPOW[1]
assert CELL_WPOW == {1: 224, 2: 416, 3: 800, 4: 1568} and ZERO_CELL_CONSTANT == 4928


def masses():
    out = {m: dict.fromkeys(LABELS, 0.0) for m in range(1, 5)}
    for p in (0, 1):
        c = grid_coefficients(p)
        assert all(abs(c[k]-c[8-k]) < 1e-12 for k in range(1, 8))
        dist = np.zeros(8)
        dist[0] = 1.0
        for m in range(1, 5):
            new = np.zeros(8)
            for t in range(8):
                for k in range(1, 8):
                    new[(t+k) % 8] += dist[t]*c[k]
            dist = new
            for lab in LABELS:
                out[m][lab] = max(out[m][lab], sum(dist[t] for t in RESIDUES[lab])*MARGIN)
    return out


MU = masses()
assert MU[1]["0"] == 0 and MU[2]["0"] <= 420.001


def keys():
    return [(n1, n3, n2, d-n1-n3-n2) for d in range(1, 5) for n1 in range(d, -1, -1)
            for n3 in range(d-n1, -1, -1) for n2 in range(d-n1-n3, -1, -1)]


KEYS = keys()
assert len(KEYS) == 69


def terms(sums, wpow=WPOW):
    """Yield (sizes, labels, charge) for every partition and labelling except all-zero."""
    for sizes in PARTITIONS:
        for labels in product(LABELS, repeat=len(sizes)):
            if all(c == "0" for c in labels):
                continue
            charge = 1.0
            for m, c in zip(sizes, labels):
                charge *= wpow[m]*MU[m][c] if c == "0" else 2**(m-1)*MU[m][c]
            key = tuple(labels.count(c) for c in ("1", "3", "2", "4"))
            yield sizes, labels, charge*sums[key]


def error(sums, wpow=WPOW):
    return sum(t for _, _, t in terms(sums, wpow))*MARGIN


def parse_mod8(line):
    v = [int(x) for x in line.split()]
    assert len(v) == 2+len(KEYS)
    return v[0], v[1], {key: x/SCALE for key, x in zip(KEYS, v[2:])}


def low_fourth_mod8(mod8_line, par_row):
    r, _, sums = parse_mod8(mod8_line)
    assert par_row[0] == r
    return MAIN+int(error(sums))+1


def root4_up(q):
    r = int(round(q**.25))
    while r**4 < q:
        r += 1
    while (r-1)**4 >= q:
        r -= 1
    return r


def cell_fourth(cell_line):
    """E Y^4 for the proxy Y of the 128 rows of one cell."""
    _, _, sums = parse_mod8(cell_line)
    return CELL_MAIN+int(error(sums, CELL_WPOW))+1


def low_fourth_zero_cell(cell_line):
    return (ZERO_CELL_CONSTANT+root4_up(cell_fourth(cell_line)))**4


def completeness_check(cells=2):
    """With every attenuation equal to 1 the charged mass must cover all of (W m_p)^4."""
    wpow = WPOW if cells == 2 else CELL_WPOW
    w = [1 if t % 4 == 0 else 2 for t in range(128)]*cells
    e = [1.0, 0, 0, 0, 0]
    for x in w:
        for d in range(4, 0, -1):
            e[d] += x*e[d-1]
    fact = [1, 1, 2, 6, 24]
    sums = {key: fact[sum(key)]*e[sum(key)] for key in KEYS}
    main = 0.0
    for sizes in PARTITIONS:
        term = 1.0
        for m in sizes:
            term *= wpow[m]*MU[m]["0"]
        main += term
    covered = main+error(sums, wpow)
    need = max((wpow[1]*grid_coefficients(p)[1:].sum())**4 for p in (0, 1))
    return covered, need


GROUPS = ((2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 11))
SPARSE = ((1, 9), (10, 49), (50, 99), (100, 149), (150, 3840))


def empty_cell(source, r):
    """One cell of pair r has every coefficient divisible by 8: its 128 rows never decay."""
    return any(not (source[:, c, :] % 8).any() for c in (r, r+512))


def table(staged, names):
    """Fourth roots of the modulo-4 and modulo-8 bounds by active blocks (modulo 8), pairs
    with an empty cell in their own row; then the modulo-8 roots by the number of nonzero
    coefficients in the sparser cell."""
    rows = []
    for name in names:
        par = {int(s.split()[0]): [int(x) for x in s.split()] for s in open(f"{staged}/{name}.par")}
        mod4 = {int(s.split()[0]): s for s in open(HERE/"mod4"/f"{name}.mod4")}
        mod8 = {int(s.split()[0]): s for s in open(HERE/"mod8"/f"{name}.mod8")}
        source = np.fromfile(f"{staged}/{name}.source", dtype=np.int8).reshape(30, 1024, 128)
        for r, line in mod4.items():
            q4 = low_fourth_mod4(line, par[r])**.25
            q8 = low_fourth_mod8(mod8[r], par[r])**.25 if r in mod8 else None
            active = int(mod8[r].split()[1]) if r in mod8 else int(line.split()[1])
            fill = min(int((source[:, c, :] != 0).sum()) for c in (r, r+512))
            rows.append((active, q4, q8, empty_cell(source, r), fill))
    print("| Active blocks | Pairs | Computed | Modulo-8 min | median | max |"
          " Modulo-4 min | median | max | Better of the two, median | max |")
    print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for lo, hi in GROUPS+((None, None),):
        if lo is None:
            group = [x for x in rows if x[3]]
        else:
            group = [x for x in rows if lo <= x[0] <= hi and not x[3]]
        if not group:
            continue
        q8 = [x[2] for x in group if x[2] is not None]
        q4 = [x[1] for x in group]
        best = [min(x[1], x[2]) if x[2] is not None else x[1] for x in group]
        label = "one cell empty" if lo is None else f"{lo}" if lo == hi else f"{lo}–{hi}"
        print(f"| {label} | {len(group)} | {len(q8)} | {spread(q8)} | {spread(q4)} |"
              f" {np.median(best):.0f} | {max(best):.0f} |")
    print()
    print("| Nonzero coefficients in the sparser cell | Pairs computed | Modulo-8 min | median |"
          " max | Above 800 |")
    print("|---|---:|---:|---:|---:|---:|")
    for lo, hi in SPARSE:
        q8 = [x[2] for x in rows if x[2] is not None and not x[3] and lo <= x[4] <= hi]
        print(f"| {lo}–{hi} | {len(q8)} | {spread(q8)} | {sum(q > 800 for q in q8)} |")


def spread(values):
    if not values:
        return "– | – | –"
    return f"{min(values):.0f} | {np.median(values):.0f} | {max(values):.0f}"


if __name__ == "__main__":
    if sys.argv[1:2] == ["--table"]:
        table(sys.argv[2], sys.argv[3:])
        sys.exit()
    for m in range(1, 5):
        print("mu", m, {c: round(v, 3) for c, v in MU[m].items()})
    for cells in (2, 1):
        covered, need = completeness_check(cells)
        print("%d cell(s): mass charged with no attenuation %.6e, total mass (W m)^4 %.6e"
              % (cells, covered, need))
        assert covered >= need
