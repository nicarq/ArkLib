#!/usr/bin/env python3
"""Is the measured ||z_1||^2 typical for fair independent mask signs?

usage: signnull.py DUMP_DIR [resamples]
Keeps the measured S_1 and the measured mask positions of fold L1, redraws the 110 x 31 signs
uniformly, and compares the prover's ||z_1||^2 / (31 E(S_1)) with the resampled values.
"""
import sys
import numpy as np

D = sys.argv[1]
N = int(sys.argv[2]) if len(sys.argv) > 2 else 24
rng = np.random.default_rng(20261224)
log = [l.rstrip("\n").split("\t") for l in open(f"{D}/log_prover.tsv")]
nonce = [c for l in log if l[1] == "KEPT" and "level=1" in l for c in l if c.startswith("nonce=")][0].split("=")[1]
masks = [[(int(p), int(c)) for p, c in (e.split(":") for e in line.strip().split(","))] for line in open(f"{D}/L1_n{nonce}_chal.txt")]
flat = np.fromfile(f"{D}/L1_src_logical.i8", dtype=np.int8)
cells = np.zeros(110 * 256 * 2048, dtype=np.int8)
cells[:flat.size] = flat
cells = cells.reshape(110, 256, 2048).astype(np.int32)
energy = int((flat.astype(np.int64) ** 2).sum())


def norm(masks):
    out = np.zeros((256, 2048), dtype=np.int32)
    for r, mask in enumerate(masks):
        block = cells[r]
        for pos, coeff in mask:
            out[:, pos:] += coeff * block[:, :2048 - pos]
            out[:, :pos] -= coeff * block[:, 2048 - pos:]
    return int((out.astype(np.int64) ** 2).sum()), int(out.min()), int(out.max())


real, lo, hi = norm(masks)
z = np.fromfile(f"{D}/L1_n{nonce}_z.i32", dtype=np.int32).astype(np.int64)
assert real == int((z * z).sum())
ratios, los, his = [], [], []
for _ in range(N):
    redraw = [[(p, int(s)) for (p, _), s in zip(mask, rng.choice([-1, 1], size=len(mask)))] for mask in masks]
    n, a, b = norm(redraw)
    ratios.append(n / (31 * energy)); los.append(a); his.append(b)
ratios = np.array(ratios)
real_ratio = real / (31 * energy)
print(f"{D}: prover ||z_1||^2/(31 E(S_1)) = {real_ratio:.5f}, range [{lo}, {hi}]")
print(f"   {N} fair-sign redraws on the same cells and positions: mean {ratios.mean():.5f}, sd {ratios.std(ddof=1):.5f}, "
      f"min {ratios.min():.5f}, max {ratios.max():.5f}; prover value is {(real_ratio - ratios.mean()) / ratios.std(ddof=1):+.2f} sd from the mean")
below = int((ratios < real_ratio).sum())
print(f"   RANK {D} {below} of {N} redraws lie below the prover value; mid-rank p = {(below + 0.5) / (N + 1):.4f}")
print(f"   redraw z ranges: min in [{min(los)}, {max(los)}], max in [{min(his)}, {max(his)}] (admission interval [-2184, 1911])")
