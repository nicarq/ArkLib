#!/usr/bin/env python3
"""Exact Bernstein inputs (V, M, t) of the three uses, from the functions v2.py calls. Read only."""
import sys
from fractions import Fraction as F
from pathlib import Path

sys.dont_write_bytecode = True
OFF = Path(__file__).resolve().parents[2]
for sub in ("budget", "completeness"):
    sys.path.insert(0, str(OFF / sub))
import budget as b  # noqa: E402
import chain as ch  # noqa: E402

WL = b.logical_weights()


def resp_stage(polys, field_rings, zeta):
    e2_64, v2_64 = b.uniform_digit(64)
    mf64, vf64, laws64 = b.field_stats(64, 6)
    fmax64 = sum(max(v * v for v in law) for law in laws64)
    w1, w2 = sum(WL), sum(w * w for w in WL)
    mean = polys * w1 * e2_64 + F(polys * w1, 4) + field_rings * w1 * mf64 + F(2 * zeta, 4096)
    sd_resp = b.sqrt_hi(polys * w2) * (b.sqrt_hi(v2_64) + F(1, 2)) + 2 * b.sqrt_hi(zeta) / 64
    V = sd_resp * sd_resp + field_rings * w2 * vf64
    M = max(2 * (1024 - e2_64) + 2 * (2 * b.sqrt_hi(zeta) / 64 + 1), 2 * (fmax64 - mf64))
    return mean, V, M


def show(name, V, M, t):
    tail = b.exp_hi(-t * t / (2 * (V + M * t / 3)))
    print(f"{name}: V = {float(V):.6f}, M = {float(M):.9f}, t = {float(t):.6f}, bernstein = {float(tail):.9e}, "
          f"min with Cantelli = {float(ch.upper_tail(V, M, t)):.9e}")


e2_32, v2_32 = b.uniform_digit(32)
mf32, vf32, laws32 = b.field_stats(32, 7)
fmax32 = sum(max(v * v for v in law) for law in laws32)
V_LF = 512 * sum(w * w for w in WL) * v2_32 + 108 * sum(w * w for w in WL) * vf32
M_LF = max(2 * (256 - e2_32), 2 * (fmax32 - mf32))
show("LF", V_LF, M_LF, F(192871))
mu5, V5, M5 = resp_stage(256, 64, 776026197)
show("5", V5, M5, F(572607))
mT, VT, MT = resp_stage(128, 63, 1603011704)
print("m* =", float(mT), "x_T - m* =", float(36098785 - mT))
show("T", VT, MT, 36098785 - mT)
