#!/usr/bin/env python3
"""Independent check of premise L (hr.md Section 2) on real prover dumps.

For each consecutive pair (S_h, S_{h+1}) of a dumped transcript, recompose the integer response
z_h from the response cells of S_{h+1} (cell m*depth + d is digit d of element m, coordinate-aligned),
then recover the fold masks c_r from the linear system z_h[p] = sum_r c_r * C_h[r*P + p] in
Z[X]/(X^128+1), solved per negacyclic frequency by least squares. Premise L passes for a stage when
the recovered c_r round to {-1,0,1} vectors and the integer identity holds exactly at every position.
The same solve on the logical (unpacked) cells, or with a transposed row/position map, is the control.

Usage: python layout_recover.py DUMPDIR [DUMPDIR ...]
"""
import sys
from pathlib import Path

import numpy as np

D = 128
STAGES = [  # (input size, rows, positions, successor size, response depth, base)
    ("L2", 3908608, 30, 1024, 755712, 3, 16),
    ("L3", 755712, 12, 512, 252416, 2, 32),
    ("L4", 252416, 8, 256, 114688, 2, 64),
    ("L5", 114688, 7, 128, 81152, 2, 64),
]
TW = np.exp(1j * np.pi * np.arange(D) / D)


def rd(path):
    return np.frombuffer(Path(path).read_bytes(), dtype=np.int8).astype(np.int64).reshape(-1, D)


def ntt(a):
    return np.fft.ifft(a * TW, axis=-1) * D


def intt(a):
    return np.real(np.fft.fft(a, axis=-1) / D / TW)


def negamul(c, x):
    out = np.zeros(D, dtype=np.int64)
    for j in np.nonzero(c)[0]:
        sh = np.concatenate([-x[D - j:], x[:D - j]]) if j else x
        out += c[j] * sh
    return out


def recover(cells, rows, P, z, order="row"):
    slots = np.zeros((rows * P, D), dtype=np.int64)
    slots[:len(cells)] = cells
    grid = slots.reshape(rows, P, D) if order == "row" else slots.reshape(P, rows, D).transpose(1, 0, 2)
    A = ntt(grid.astype(float))  # rows x P x D
    Z = ntt(z.astype(float))  # P x D
    ch = np.zeros((rows, D), dtype=complex)
    for f in range(D):
        sol, *_ = np.linalg.lstsq(A[:, :, f].T, Z[:, f], rcond=None)
        ch[:, f] = sol
    c = intt(ch)
    cr = np.rint(c).astype(np.int64)
    dev = float(np.max(np.abs(c - cr)))
    ok_alpha = bool(np.all(np.isin(cr, (-1, 0, 1))))
    weights = sorted(set(int(np.count_nonzero(r)) for r in cr))
    exact = all(np.array_equal(sum(negamul(cr[r], grid[r, p]) for r in range(rows)), z[p]) for p in range(P))
    return dev, ok_alpha, weights, exact


def main():
    for dd in sys.argv[1:]:
        d = Path(dd)
        print(f"# {d}")
        for name, nin, rows, P, nout, depth, base in STAGES:
            cin, lin = rd(d / f"c{nin}.i8"), rd(d / f"l{nin}.i8")
            lout = rd(d / f"l{nout}.i8")
            resp = lout[:P * depth].reshape(P, depth, D)
            z = sum(resp[:, k, :] * base**k for k in range(depth))
            if not np.any(z):
                print(f"{name}: response is zero; skipped")
                continue
            for label, cells, order in (("committed", cin, "row"), ("logical", lin, "row"),
                                        ("committed, position-major", cin, "pos")):
                dev, ok, w, exact = recover(cells, rows, P, z, order)
                print(f"{name} {label:26s}: max |c - round(c)| = {dev:.2e}; entries in {{-1,0,1}}: {ok}; "
                      f"row weights {w}; exact integer identity at all {P} positions: {exact}")


if __name__ == "__main__":
    main()
