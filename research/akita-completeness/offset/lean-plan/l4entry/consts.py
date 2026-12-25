#!/usr/bin/env python3
"""Exact rationals behind completeness-v2.md Lemma 5.4, for L4Entry.lean.

Usage: python3 -I consts.py
Reads offset/budget/budget.py only (digit laws, colex law).
"""
import sys
from fractions import Fraction as F
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "budget"))
import budget as b  # noqa: E402

D = 128
WL = b.logical_weights()
PW = b.packed_weights()


def show(name, x):
    x = F(x)
    print(f"{name} = {x.numerator}/{x.denominator} ~ {float(x):.12g}")


pis = sorted(b.PI, reverse=True)
show("ez2", 30 * 256 * sum(pis[:56]))
show("WSTAR", b.WSTAR)
s_k = [sum(PW[x] * b.PI[(k - x) % D] for x in range(D)) for k in range(D)]
show("diagsum = sum_k w_k^2 s_k", sum(WL[k] ** 2 * s_k[k] for k in range(D)))
show("Sd2 = sum_k (w_k s_k)^2", sum((WL[k] * s_k[k]) ** 2 for k in range(D)))
e2, v2 = b.uniform_digit(32)
show("e2_32", e2)
show("v2_32", v2)
mf, vf, laws = b.field_stats(32, 7)
show("mf32", mf)
show("vf32", vf)
show("fmax32", sum(max(v * v for v in law) for law in laws))
print("field_range(32,7)", b.field_range(32, 7), "field_range(16,8)", b.field_range(16, 8))
print("sum PW^2", sum(w * w for w in PW), "sum WL", sum(WL), "sum WL^2", sum(w * w for w in WL))
