#!/usr/bin/env python3
"""Colex ranks of the recovered L2/L3 masks (the colex law of the first 2^98 ranks, completeness.md 2.3).
Usage: python masks_colex.py DUMPDIR [...]"""
import sys
from math import comb, log2
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from masks_opnorm import masks  # noqa: E402
from layout_recover import STAGES  # noqa: E402

def rank(c):
    s = sorted(int(i) for i in (c != 0).nonzero()[0])
    return sum(comb(a, i + 1) for i, a in enumerate(s))

for dd in sys.argv[1:]:
    for name, *st in STAGES:
        c = masks(Path(dd), *st)
        rs = [rank(r) for r in c if r.any()]
        print(f"{Path(dd).parent.name} {name}: max log2 colex rank {max(log2(r + 1) for r in rs):.3f}; all < 2^98: {all(r < 2**98 for r in rs)}")
