from math import ceil

from dirprice import F, bounds, levels
from localtilt import envelope
from tiltsquare import mixed, price

for a, (k, v, f) in zip(levels, bounds, strict=True):
    f *= 10**6
    cs = []
    for s in (".96", "1.72"):
        b, m, n = envelope(k, v, f, F(s))
        cs.extend((float(b), float(m), float(n)))
    print(a, *cs, ceil(1000 * mixed(price(k, v, f, 5), F(".06"))) / 1000, flush=True)
