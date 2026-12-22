from fractions import Fraction as F
from math import ceil
import json
from scalar import simplex
from spancount import moments
from fixed_parity import curves

SCALE = 10**9
CENTERS = [4816, 6400, 7168, 8000, 9000, 9632, 11000, 12000, 13000]


def price(y, mu):
    z = [F(64 - h, 64) for h in range(129)]
    n = len(mu)
    rowmax = max(y + [1])
    a = [[1] + [float(mu[k] - x**k) for k in range(1, n)] for x in z]
    b = [float(1 - l / rowmax) for l in y]
    coef = simplex(a, b)
    c = [0] + [max(0, round(g * float(rowmax) * SCALE)) for g in coef[1:]]
    c[0] = ceil(
        max(l * SCALE - sum(a * x**k for k, a in enumerate(c)) for x, l in zip(z, y))
    )
    return c


if __name__ == "__main__":
    tab = curves()
    out = []
    for mu in moments(12):
        row = [price(values, mu) for values in tab]
        for t in CENTERS:
            row.extend(
                [price([max(F(0), x - t) ** k for x in tab[0]], mu) for k in [1, 2]]
            )
            row.append(price([F(x > t) for x in tab[0]], mu))
        out.append(row)
    json.dump(out, open("conditional.json", "w"))
