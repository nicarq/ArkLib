#!/usr/bin/env python3
"""Exact E z_2[p,i]^2 = sum_r sum_x (Pack s_{r,p})_x^2 pi_{i-x} under the colex law (budget.PI), for the
synthetic and dumped S_2 inputs of sim.py, against completeness.md Lemma 7.3's 105,744.44.
Usage: python ez2_exact.py"""
import sys
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(HERE.parent / "budget"))
import budget as b  # noqa: E402
from sim import PK, load_s2, D  # noqa: E402
pi = np.array([float(x) for x in b.PI])
rng = np.random.default_rng(0)
names = ["syn:ext_m8", "syn:ext_p7", "syn:alt", "syn:mult_half", "syn:uniform", "syn:equal_rand", "syn:sparse"] + \
        [f"dump:/tmp/akita-w6/runs/dump_{d}/dump" for d in ("dense_s0", "const_64", "dig64_pt_zero", "digset_m16_0", "reach_v4_k32_per2", "single_one")]
circ = np.array([[pi[(i - x) % D] for x in range(D)] for i in range(D)])
for nm in names:
    S2 = load_s2(nm, rng).reshape(30, 1024, D)
    phys2 = (S2 @ PK.T) ** 2  # 30 x 1024 x 128
    ez = phys2.sum(axis=0) @ circ.T  # 1024 x 128: sum_x phys^2_x pi_{i-x}
    e_pack = float(phys2.sum(axis=2).max())
    print(f"{nm.split('/')[-2] if nm.startswith('dump') else nm}: max_(p,i) E z_2^2 = {ez.max():,.1f}; max per-cell packed energy {e_pack:,.0f} (<= 14,336); max |packed| {int(np.sqrt(phys2.max()))}")
