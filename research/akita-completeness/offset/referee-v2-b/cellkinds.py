#!/usr/bin/env python3
"""Cell kinds of S_3, S_4, S_5, S_T in a dump, compared with premise L (hr.md Section 2).

Z: all-zero cell; B: every digit in {-1, 0} and some -1; else O (other). Prints runs of kinds
and the counts premise L predicts. Usage: python cellkinds.py DUMPDIR
"""
import sys
from pathlib import Path
import numpy as np

D = 128
PRED = {  # size: (rows, positions, response cells, field rings, field depth, binary cells)
    755712: (12, 512, 3072, 330, 8, 192),
    252416: (8, 256, 1024, 108, 7, 192),
    114688: (7, 128, 512, 64, 6, 0),
    81152: (5, 128, 256, 63, 6, 0),
}


def kinds(cells):
    out = []
    for c in cells:
        if not c.any():
            out.append("Z")
        elif set(np.unique(c)) <= {-1, 0}:
            out.append("B")
        else:
            out.append("O")
    return out


def runs(ks):
    res, start = [], 0
    for i in range(1, len(ks) + 1):
        if i == len(ks) or ks[i] != ks[start]:
            res.append((start, i - 1, ks[start]))
            start = i
    return res


for size, (rows, P, nresp, nf, fd, nbin) in PRED.items():
    l = np.frombuffer(Path(sys.argv[1], f"l{size}.i8").read_bytes(), dtype=np.int8).astype(int).reshape(-1, D)
    ks = kinds(l)
    pred_field_end = nresp + nf * fd
    r = runs(ks)
    compact = [(a, b, k) for a, b, k in r if not (k == "O" and b < nresp)]
    print(f"size {size}: {len(l)} dumped cells, slots {rows}x{P} = {rows * P}; L predicts response [0,{nresp}), "
          f"field [{nresp},{pred_field_end}), binary [{pred_field_end},{pred_field_end + nbin}), zero above")
    print("   runs outside the response block: " + ", ".join(f"{a}-{b}:{k}" for a, b, k in compact if b >= nresp))
    okB = all(k == "B" for k in ks[pred_field_end:pred_field_end + nbin])
    okF = all(k == "O" for k in ks[nresp:pred_field_end])
    okZ = len(l) == pred_field_end + nbin
    print(f"   field block all non-binary: {okF}; binary block all binary: {okB}; dump ends at the predicted zero tail: {okZ}")
