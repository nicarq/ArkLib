"""Checks of the one-cell mode of lowmod8.cpp and of lowfourth8.low_fourth_zero_cell (mod8.md
section 8).

    python -B lowmod8_cell_check.py LOWMOD8_BINARY STAGED_DIR > lowmod8_cell_check.log

1. coverage  with every attenuation 1 the one-cell charge covers (224 sum |c|)^4.
2. unit      lowmod8 --cell-unit: every sum is at least d! e_d(w) over the 128 rows of the cell.
3. direct    every one-row and two-row sum over the rows of the cell, recomputed with equation
             (1) at the tuple's own site positions. lowmod8 --cell must never be below it.
4. stored    every line of mod8/NAME.cell is reproduced, and its cell r + 512 is all zero.
5. truth     sampled E Y^4 and E X^4 under the real law against the two bounds (numerical
             experiment); X + 4928 = Y is checked on every sample through the all-zero rows.
"""
import sys
from math import factorial
from pathlib import Path

import numpy as np

from lowfourth8 import (KEYS, ZERO_CELL_CONSTANT, cell_fourth, completeness_check,
                        low_fourth_zero_cell, parse_mod8)
from lowmod8_check import (CLASS, LOSS, POSITION, SCALE, WT, elementary, live_blocks, n, rows_of,
                           run, sample_x)

HERE = Path(__file__).resolve().parent
CELL_WT = WT[0::2]


def check_unit(binary, source, r):
    v = [int(x) for x in run(binary, source, "--cell-unit", 0, r).split()]
    e = elementary(CELL_WT.tolist())
    ratios = []
    for key, got in zip(KEYS, v[2:]):
        d = sum(key)
        want = factorial(d)*e[d]*SCALE
        assert got >= want, (r, key, got, want)
        ratios.append(got/want)
    print(f"unit pair {r}: every sum >= d! e_d(w) over one cell; overcount ratio"
          f" {min(ratios):.4f} to {max(ratios):.4f}", flush=True)


def direct(src, r):
    blocks = live_blocks(src, r)
    a = rows_of(src, r)[0::2][:, blocks, :].reshape(128, -1)
    coef = np.tile(POSITION, len(blocks))
    mult = np.array([(L*a) % 8 for L in range(1, 8)], dtype=np.int8)
    out = {key: 0.0 for key in KEYS if sum(key) <= 2}

    def key_of(classes):
        return tuple(sum(1 for c in classes if c == k) for k in range(4))

    for L in range(1, 8):
        b = np.exp(-(LOSS[mult[L-1]] @ coef))
        out[key_of([CLASS[L]])] += float((CELL_WT*b).sum())/(1 if CLASS[L] == 3 else 2)
    for i in range(128):
        w = CELL_WT[i]*CELL_WT.astype(float)
        w[i] = 0.0
        for L1 in range(1, 8):
            v = (mult[L1-1][i][None, None, :]+mult) % 8
            b = np.exp(-(LOSS[v] @ coef))
            c1 = CLASS[L1]
            for L2 in range(1, 8):
                c2 = CLASS[L2]
                if c2 < c1:
                    continue
                out[key_of([c1, c2])] += float((w*b[L2-1]).sum())/2**((c1 != 3)+(c2 != 3))
    return len(blocks), out


def check_direct(binary, source, src, name, r):
    _, active, got = parse_mod8(run(binary, source, "--cell", 0, r))
    blocks, want = direct(src, r)
    assert blocks == active
    ratios = []
    for key, value in want.items():
        ratio = (got[key]+1e-12)/(value+1e-12)
        assert ratio >= 1-1e-9, (name, r, key, got[key], value)
        ratios.append(ratio)
    print(f"direct {name} pair {r} active {active}: lowmod8 --cell / direct from"
          f" {min(ratios):.4f} to {max(ratios):.4f} over the 14 sums with d <= 2", flush=True)


def check_stored(binary, source, src, name):
    lines = (HERE/"mod8"/f"{name}.cell").read_text().splitlines()
    zero = [r for r in range(512) if not src[:, r+512, :].any()]
    assert [int(s.split()[0]) for s in lines] == zero
    assert all(src[:, r, :].any() for r in zero)
    again = run(binary, source, "--cell", 0, *zero).splitlines()
    assert again == lines
    roots = [low_fourth_zero_cell(s)**.25 for s in lines]
    cell = [cell_fourth(s)**.25 for s in lines]
    print(f"stored {name}: {len(lines)} pairs with cell r + 512 all zero, every line reproduced;"
          f" fourth root of the bound on E Y^4 {min(cell):.0f} to {max(cell):.0f}, on E X^4"
          f" {min(roots):.0f} to {max(roots):.0f}", flush=True)
    return dict(zip(zero, lines))


def check_truth(src, name, r, line, proposals, seed):
    X, m4, se = sample_x(src, r, proposals, seed)
    Y = X+ZERO_CELL_CONSTANT
    y4, ye = float((Y**4).mean()), float((Y**4).std()/np.sqrt(len(Y)))
    qy, qx = cell_fourth(line), low_fourth_zero_cell(line)
    assert qy > y4 and qx > m4
    print(f"truth {name} pair {r}: {len(X)} proposals; E Y^4 sampled fourth root {y4**.25:.0f}"
          f" (+-{100*ye/y4:.0f}% in E Y^4), bound {qy**.25:.0f}, {(qy-y4)/ye:.0f} standard errors"
          f" above; E X^4 sampled {m4**.25:.0f}, bound {qx**.25:.0f}", flush=True)


def zero_rows_constant(src, r):
    """The rows of cell r + 512 have every coefficient 0, so their part of X is -22 * 224."""
    a = rows_of(src, r)[1::2]
    assert not a.any()
    return -22*int(WT[1::2].sum())


if __name__ == "__main__":
    binary, staged = sys.argv[1], sys.argv[2]
    for cells in (1,):
        covered, need = completeness_check(cells)
        assert covered >= need
        print("coverage: one cell, mass charged with no attenuation %.6e >= total mass %.6e"
              % (covered, need), flush=True)
    for name, direct_pairs, truth_pairs in (("single", (171, 75), (171, 358)),
                                            ("right", (123,), (170,)),
                                            ("scatterEdge", (74,), (67,))):
        source = f"{staged}/{name}.source"
        src = np.fromfile(source, dtype=np.int8).reshape(30, 1024, n)
        stored = check_stored(binary, source, src, name)
        check_unit(binary, source, direct_pairs[0])
        for r in direct_pairs:
            assert zero_rows_constant(src, r) == -ZERO_CELL_CONSTANT
            check_direct(binary, source, src, name, r)
        for k, r in enumerate(truth_pairs):
            check_truth(src, name, r, stored[r], 20000, 100+k)
