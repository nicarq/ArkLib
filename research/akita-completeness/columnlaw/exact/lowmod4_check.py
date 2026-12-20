"""Independent check of lowmod4.cpp on subsets of one and two rows.

    python -B lowmod4_check.py LOWMOD4_BINARY STAGED_DIR NAME PAIR...

For each pair the sums R(1,0), R(0,1), R(2,0), R(1,1), R(0,2) are recomputed from the signed
rotation rows themselves, over all ordered tuples of distinct rows and all sign patterns, with
no orbit representatives and no bit planes. lowmod4 must be at least the direct value. It may
exceed it: a pair of rows at distance 128 is its own second representative, and the integer
exponential table rounds every term up to at least 10^-12. The ratios are printed.
"""
import subprocess
import sys

import numpy as np

n = 128
K = np.arange(n)
IDX = (K[:, None]-K[None, :]) % n
SIGN = np.where(K[:, None] < K[None, :], -1, 1)
WT = np.where(np.arange(256)//2 % 4 == 0, 1, 2)          # row index 2 t + cell


def rows_of(src, r):
    cells = src[:, [r, r+512], :].astype(np.int64)        # (30, 2, 128)
    a = cells[:, :, IDX]*SIGN                              # (30, 2, t, s)
    return a.transpose(2, 1, 0, 3).reshape(256, 30*n)      # row 2 t + cell


def bound(v, active):
    h1 = (v % 2 == 1).sum(axis=-1)
    h2 = (v % 4 == 2).sum(axis=-1)
    e = np.maximum(0, 245*(76*h1+292*h2)-292*765*active)//1000
    return np.exp(-np.minimum(e, 70000)/1000.0)


def direct(src, r):
    a = rows_of(src, r)
    active = int(((src[:, [r, r+512], :] % 4) != 0).any(axis=(1, 2)).sum())
    out = {}
    out[1, 0] = float((WT*bound(a, active)).sum())
    out[0, 1] = float((WT*bound(2*a, active)).sum())
    s20 = s11 = s02 = 0.0
    for i in range(256):
        w = WT[i]*WT
        w[i] = 0
        s20 += (w*(bound(a[i]+a, active)+bound(a[i]-a, active))/2).sum()
        s11 += (w*bound(a[i]+2*a, active)).sum()
        s02 += (w*bound(2*a[i]+2*a, active)).sum()
    out[2, 0], out[1, 1], out[0, 2] = s20, s11, s02
    return out


if __name__ == "__main__":
    binary, staged, name = sys.argv[1:4]
    src = np.fromfile(f"{staged}/{name}.source", dtype=np.int8).reshape(30, 1024, n)
    worst = 0.0
    for r in map(int, sys.argv[4:]):
        line = subprocess.run([binary, name, str(r), str(r+1)], cwd=staged, capture_output=True, text=True).stdout.split()
        got = dict(zip([(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)], (int(x)/1e12 for x in line[2:7])))
        want = direct(src, r)
        for key in want:
            ratio = (got[key]+1e-12)/(want[key]+1e-12)
            assert ratio >= 0.999999, (name, r, key, got[key], want[key])
            worst = max(worst, ratio)
        print(name, "pair", r, "active", line[1],
              {k: f"{want[k]:.4g} x{(got[k]+1e-12)/(want[k]+1e-12):.3f}" for k in want}, flush=True)
    print("largest lowmod4/direct ratio", worst)
