"""What-if: shift by the SAMPLED first-harmonic mean (not a certificate). python3 whatif.py NAME..."""
import json, sys
import numpy as np
from price import allowance, debit, ppm
from cert import second_width
from shift import options
for name in sys.argv[1:]:
    cols = json.load(open(f"data/{name}.json"))
    muA = np.load(f"data/{name}.mu.npy")[2]
    tot_g = tot_s = 0
    for c in cols:
        j = c["j"]; base = allowance(j)
        par_ok = c["parity"] >= 500
        p, t, mn = c["second"]
        wb = second_width(p, t, mn)
        gamma = max(0, int(-muA[j]))
        best = None
        plain = None
        for s, w in options(c, gamma):
            ctr = c["u"]-s+c["images"]-(224 if par_ok else 0)
            ww = w+(19 if par_ok else 0)
            d = min(debit(ctr, base, ww+wb, c["v"]-18903, 4710), debit(ctr, base, ww, c["v"], 7520))
            if s == 0 and plain is None:
                plain = d
                tot_g += d
            best = d if best is None else min(best, d)
        tot_s += best
    print(f"{name:16s} general {ppm(tot_g):9.1f} with sampled-mean shift {ppm(tot_s):9.1f}", flush=True)
