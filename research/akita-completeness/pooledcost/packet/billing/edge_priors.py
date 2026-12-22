import json
from fractions import Fraction as Q
from functools import cache
from math import ceil
from pathlib import Path

from chunks import BAD, DENSITY, aligned, channel, count, layers
from quarter2 import aligned_even
from quartic import STARTS, patterns
from span import deg, dist

assert __debug__


@cache
def window(u, v, s, odd):
    total = Q(0)
    for n, k in layers():
        d = count(n, (s + u) % 128, 16 + u - v)
        total += aligned_even(n, k, (d,)) if odd else aligned(n, k, (d,), False)
    price = total * DENSITY / 2**98 + BAD
    return min(Q(ceil(10**12 * price), 10**12), Q(1) if odd else channel(2, u, v))


def quarter(w, s):
    taps = [t for lane in w for t, c in lane if c % 2]
    if taps:
        return window(min(taps), max(taps), s, True)
    taps = [t for lane in w for t, c in lane]
    return window(min(taps), max(taps), s, False) if taps else Q(1)


def make():
    words = {k: patterns(k) for k in (1, 2)}
    slots = dist()
    old = [Q(x) for x in json.loads(Path("counts.json").read_text())[2]]
    results = []
    for s in STARTS:
        vals = [Q(0)] * 13
        for (g, v), multiplicity in slots.items():
            p = window(deg(g & -g), v, s, False) if g else 1
            for j, m in enumerate(multiplicity):
                vals[j] += Q(m, 128**j) * p
        assert all(x <= y for x, y in zip(vals, old, strict=True))
        for k in (1, 2):
            v = sum(c * quarter(w, s) for w, c in words[k].items()) / sum(
                words[k].values()
            )
            vals.append(Q(ceil(v * 10**9), 10**9))
        results.append(vals)
    print("signed edge maxima", *[float(max(q[t] for q in results)) for t in (13, 14)])
    Path("edge-grid.json").write_text(json.dumps([list(map(str, x)) for x in results]))


if __name__ == "__main__":
    make()
