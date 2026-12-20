"""Present and generalized one-column charges from the inputs written by inputs.py.

    python3 -B cert.py DATADIR NAME...

present     directl3/direct.py certificates + marginal.py debit; a failed input
            costs the full price (columnlaw/roots/charge.py, without top-31).
general     the same inequalities with every threshold removed:
            * parity below 500: keep 9856+X, i.e. centre +224 and no Pi term;
            * second harmonic split with the actual L and P2 of second.cpp
              (|B| <= 896 c <= 2985 by directl3/spectral.py if its matching minimum is negative),
              or no split at all: remainder R with |R| <= 7520, E R^2 <= v;
            * any width, any v, any centre; buffered debit.
Every number printed is a mean over the 512 columns in ppm of the price unit.
"""
import json
import sys
from math import isqrt
from pathlib import Path

from price import N, UNIT, allowance, debit, ppm


def root4_up(x):
    r = isqrt(isqrt(x))
    while r**4 < x:
        r += 1
    return r


def second_width(p, t, minimum):
    if minimum < 0:
        return 2985
    # 44.4^2 (3*416^2 + 3*832 p/U + (t/U)^2) with p,t in units of 1/U
    q = -(-197136*(3*416**2*UNIT**2+3*832*p*UNIT+t*t)//(100*UNIT**2))
    return root4_up(q)


def column_options(c):
    j = c["j"]
    par_ok = c["parity"] >= 500
    s = c["u"]+c["images"]-(224 if par_ok else 0)
    wb = c["w"]+(19 if par_ok else 0)
    p, t, minimum = c["second"]
    v = c["v"]
    assert v >= 18904
    split = (s, wb+second_width(p, t, minimum), v-18903, 4710)
    nosplit = (s, wb, v, 7520)
    return split, nosplit


def present(c):
    j = c["j"]
    p, t, minimum = c["second"]
    ok = (c["parity"] >= 500 and minimum >= 0 and 0 <= p <= UNIT//1000 and 0 <= t <= 16*UNIT
          and c["v"] <= 31617 and c["w"]+199 <= (1419 if j < 240 else 1299)
          and c["u"]-224+c["images"] <= 54000)
    if not ok:
        return N*UNIT-allowance(j), False
    s = c["u"]-224+c["images"]
    return debit(s, allowance(j), c["w"]+199, 12714, 4710), True


def general(c):
    base = allowance(c["j"])
    return min(debit(opt[0], base, *opt[1:]) for opt in column_options(c))


def evaluate(path):
    cols = json.loads(Path(path).read_text())
    pres = gen = 0
    fails = 0
    for c in cols:
        d, ok = present(c)
        pres += d
        fails += not ok
        gen += general(c)
    return ppm(pres), fails, ppm(gen)


if __name__ == "__main__":
    data = Path(sys.argv[1])
    for name in sys.argv[2:]:
        a, f, b = evaluate(data/(name+".json"))
        print(f"{name:22s} present {a:14.1f} failed {f:3d} general {b:14.1f}", flush=True)
