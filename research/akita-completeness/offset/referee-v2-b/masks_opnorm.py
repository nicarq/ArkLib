#!/usr/bin/env python3
"""Operator norms max_k |c_hat(k)| of the fold masks recovered by layout_recover.py from dumps.

L4 and L5 masks should pass the production filter gamma <= 13 (refs/op_norm.rs); L2 and L3 are
unfiltered. Usage: python masks_opnorm.py DUMPDIR [...]
"""
import sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from layout_recover import STAGES, rd, recover, ntt, intt, D

def masks(d, nin, rows, P, nout, depth, base):
    cin = rd(d / f"c{nin}.i8"); lout = rd(d / f"l{nout}.i8")
    resp = lout[:P * depth].reshape(P, depth, D)
    z = sum(resp[:, k, :] * base**k for k in range(depth))
    slots = np.zeros((rows * P, D), dtype=np.int64); slots[:len(cin)] = cin
    A = ntt(slots.reshape(rows, P, D).astype(float)); Z = ntt(z.astype(float))
    ch = np.array([np.linalg.lstsq(A[:, :, f].T, Z[:, f], rcond=None)[0] for f in range(D)]).T
    return np.rint(intt(ch)).astype(int)

def _main():
  for dd in sys.argv[1:]:
      d = Path(dd)
      for name, nin, rows, P, nout, depth, base in STAGES:
          c = masks(d, nin, rows, P, nout, depth, base)
          g = np.max(np.abs(ntt(c.astype(float))), axis=1)
          print(f"{d.parent.name} {name}: weights {sorted(set(np.count_nonzero(c, axis=1)))}, op norms max {g.max():.3f} min {g.min():.3f}; all <= 13: {bool(np.all(g <= 13))}")

if __name__ == '__main__':
    _main()
