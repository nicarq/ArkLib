from ast import literal_eval
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from os import environ
from pathlib import Path

from carry_grid import KNOTS, up
from middle_grid import logceil, sqrt_up


def interpolate(a, b, lo, hi, j):
    assert a <= j <= b
    out = []
    for (t, l), (u, h) in zip(lo, hi, strict=True):
        assert t == u and 0 <= l <= h
        out.append((t, up((b - j) * l + (j - a) * h, b - a)))
    return tuple(out)


@cache
def curves():
    raw = {}
    for line in (Path(environ["TMPDIR"]) / "carry_grid.log").read_text().splitlines():
        key, weight, data = line.split(" ", 2)
        j = int(key)
        assert int(weight) == 101 * (44 - j) + 23 * max(0, 12 - j)
        raw[j] = literal_eval(data)
    assert tuple(raw) == KNOTS
    out = []
    for j in range(24):
        a, b = next((a, b) for a, b in pairwise(KNOTS) if a <= j <= b)
        assert not (a < 12 < b)
        out.append(tuple(interpolate(a, b, raw[a][i], raw[b][i], j) for i in range(2)))
    return out


def single(loss, tables):
    energy, directional = tables
    u = min(14336, min(up(x + loss, t) for t, x in energy))
    v2 = min(up(u * ((x + loss) * 10000) ** 2, (9807 * t) ** 2) for t, x in directional)
    return u, min(103000, 8 * u, sqrt_up(v2))


def sum_cap(y):
    assert len(y) == 24 and all(a <= b for a, b in pairwise(y))
    q = list(y)
    for _ in range(7):
        q = [max(q[k - j] + y[j] for j in range(k + 1)) for k in range(24)]
    return q[-1]


@cache
def middle(p):
    a = F(201, 200) / p
    loss = logceil(a.numerator, a.denominator)
    sites = [single(loss, tables) for tables in curves()]
    return tuple(F(sum_cap(y), 8) for y in zip(*sites, strict=True))


def main():
    assert __debug__
    for i in (3, 5, 8, 10, 20, 40, 60):
        p = F(1, 2**i)
        print(
            "mass exponent, sum of eight energy and spectrum ceilings",
            i,
            *(8 * x for x in middle(p)),
        )


if __name__ == "__main__":
    main()
