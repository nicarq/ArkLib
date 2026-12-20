"""Per-pair mass statistics: python mass.py DIR NAME... (numpy). Measured, not a certificate."""
import sys, numpy as np
d=sys.argv[1]
for name in sys.argv[2:]:
    src=np.fromfile(f"{d}/{name}.source",dtype=np.int8).reshape(30,1024,128).astype(np.int64)
    norm=(src**2).sum(axis=2)                    # (30,1024) cell energies
    nz=(src!=0).any(axis=2)
    gen=((src!=0).sum(axis=2)>=64)&~(src%2==0).all(axis=2)
    pair_mass=norm[:,:512]+norm[:,512:]          # per block per pair
    rowvar=0.242*(norm[:,:512].sum(0)+norm[:,512:].sum(0))/2   # approx E z^2 per row
    per_nz=nz[:,:512].sum(0)+nz[:,512:].sum(0); per_gen=gen[:,:512].sum(0)+gen[:,512:].sum(0)
    q=np.percentile(np.sqrt(rowvar),[0,10,50,90,100])
    print(f"{name:18s} sd(z) pct0/10/50/90/100 {q[0]:6.1f} {q[1]:6.1f} {q[2]:6.1f} {q[3]:6.1f} {q[4]:6.1f} | nonzero cells/pair {per_nz.min():2d}/{per_nz.mean():4.1f} | generic dense {per_gen.min():2d}/{per_gen.mean():4.1f}/{per_gen.max():2d} | zero blocks {int((~nz.any(axis=1)).sum())}")
