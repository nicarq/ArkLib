import json
from fractions import Fraction as Q
from functools import cache
from math import ceil
from pathlib import Path

from lp import simplex
from packfit import DEN, grid

assert __debug__


@cache
def points():
    vals = {
        (n, d): dict(z) for n, d, z in json.loads(Path("low-sectors.json").read_text())
    }
    for n, t, z in json.loads(Path("low-fine.json").read_text()):
        vals[n, 0] = dict(z)
    return [
        (n, j, y, c, min(vals[n, 0][0], vals[n, j][0])) for n, j, y, c, p in grid(1)
    ]


def make(prior):
    rows = []
    labels = []
    top = max(r[-1] for r in points())
    for n, j, y, c, v in points():
        x = min(c, key=lambda q: q[1])
        row = [*y, x[0] * DEN // 128, x[1] * DEN // 16384]
        rows.append(
            [1, *[float(u - Q(r, DEN)) for u, r in zip(prior[1:], row, strict=True)]]
        )
        labels.append(top - v)
    r = simplex(rows, labels)
    coeff = list(map(round, r[1:]))
    assert min(coeff) >= 0 and len(coeff) == 14
    c0 = max(
        v * DEN
        - sum(w * x for w, x in zip(coeff[:12], y, strict=True))
        - min((coeff[12] * a * 128 + coeff[13] * b) * (DEN // 16384) for a, b in c)
        for n, j, y, c, v in points()
    )
    price = ceil(Q(c0, DEN) + sum(w * x for w, x in zip(coeff, prior[1:], strict=True)))
    return price, c0, coeff


def main():
    priors = [[Q(x) for x in r] for r in json.loads(Path("exact.json").read_text())]
    priors.extend(
        [[Q(x) for x in r] for r in json.loads(Path("edge-grid.json").read_text())]
    )
    assert len(priors) == 35
    results = [make(r) for r in priors]
    Path("mean-rules.json").write_text(json.dumps(results))
    z = [price for price, a, c in results]
    print("moment means millionths", z)
    single = ceil(Q(sum(z[:16]), 16))
    edge = ceil(Q(sum(z[19:]), 16))
    gain = [14336 - ceil(Q(x, 10**6)) for x in (single, *z[16:19], edge)]
    print("F0 gains 1,2,3-7,8,edge", gain)
    Path("mean-gains.json").write_text(json.dumps(gain))


if __name__ == "__main__":
    main()
