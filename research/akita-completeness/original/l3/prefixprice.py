from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

from certificate import (
    PROB,
    K,
    M,
    P,
    check_pair,
    cos_range,
    exp_up,
    kernel,
    mag,
    pair_bound,
    sin_range,
    times,
)
from colexratio import logprice
from spectral_test import TABLE
from spectrum import FIRST, PRICE_BITS, prices
from table import build
from tiles import TABLE as plain
from tiles import UNIT, quantile

assert __debug__
ALLOWED = prices()


@cache
def components(q, rule):
    assert q in ALLOWED
    ch = [(q**a + q ** (-a)) / 2 for a in range(17)]
    sh = [(q ** (-a) - q**a) / 2 for a in range(17)]
    h = pair_bound(ch[16] - 1)
    e = max(35000, min(145000, round(17500000 / max(1, (1 - q) * 10000 - 52))))
    common = 0
    terms = []
    for j in range(FIRST):
        k = kernel(j, q, ()) * (2 if j else 1)
        z = []
        for a in range(17):
            x = times(cos_range(j * a), ch[a])
            y = times(sin_range(j * a), sh[a])
            z.append((x, y, mag(x, y)))
        if check_pair(z):
            common += k * h
        else:
            vals = tuple(max(0, x[2] - P) for x in z)
            C, u, discount = rule(vals, e, tuple(z))
            assert u[0] == 0
            terms.append((k * C, u, discount))
    return common, terms


@cache
def column(E, q, t, rule):
    assert 0 < E <= 768 * 256
    common, terms = components(q, rule)
    factor = (q ** (-16) + q**16) / 2 - 1
    err = (
        F(65536 * 5 * K, (1 << PRICE_BITS) * P**2)
        * q**t
        * exp_up(PROB * factor * E / 256)
    )
    scale = F(65536, M) * q**t * UNIT / P**2
    out = []
    for a in range(1, 17):
        v = common
        for w, u, d in terms:
            x = F(E, a * a) * u[a]
            v += ceil(F(w * exp_up(x), P) * (1 - x * d))
        out.append(ceil(v * scale + UNIT * err))
    return tuple(out)


@cache
def rows(E, s, t, rule):
    return [
        a + b
        for a, b in zip(
            column(E, F(10000 - s, 10000), 496, rule),
            column(E, F(10000 - t, 10000), 529, rule),
            strict=True,
        )
    ]


def run(rule, check):
    fresh = build(lambda x, s, t: rows(x, s, t, rule))
    y = [
        min(fresh[min(j, len(fresh) - 1)], TABLE[min(j, len(TABLE) - 1)])
        for j in range(max(len(fresh), len(TABLE)))
    ]
    assert y == sorted(y) and y[-1] == 512 * UNIT
    assert y[51500 // 50] == check
    for n in (4, 5):
        for i in range(3):
            limit = ceil(F(quantile(i) + 14336 * 7 + 224, 50))
            assert (
                max(plain[j] - y[j + 60 * (n - i)] for j in range(limit + 1)) <= 50000
            )
    for e in (
        40000,
        45000,
        50000,
        51500,
        53000,
        55000,
        58000,
        60000,
        65000,
        70000,
        80000,
    ):
        print(e, TABLE[e // 50], y[e // 50], flush=True)
    print("limit", 50 * max(j for j, k in enumerate(y) if k <= 975000000))
    return "".join(f"{50 * j} {k}\n" for j, k in enumerate(y))


def check(rule, name, expected):
    parser = ArgumentParser()
    parser.add_argument("--emit", type=Path)
    output = parser.parse_args().emit
    prices = run(rule, expected)
    if output is not None:
        output.write_text(prices)
    elif Path(__file__).with_name(name).read_text() != prices:
        raise ValueError(f"generated file differs from {name}")


if __name__ == "__main__":
    check(logprice, "prefix.txt", 455300381)
