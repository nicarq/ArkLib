"""Verified conditional Fourier prices for columns supplied by the T₂ image grid."""

import argparse
from functools import cache
from math import ceil
from pathlib import Path

from certificate import PROB, F, K, P, column, exp_up
from spectrum import FIRST, PRICE_BITS, prices
from table import build
from tiles import TABLE, UNIT

ALLOWED = prices()
PATH = Path(__file__).with_name("conditional.txt")


def one(E, idx, q):
    assert q in ALLOWED
    factor = (q ** (-16) + q**16) / 2 - 1
    high = 65536 * q ** (496 if idx == 0 else 529) * 5 * K / ((1 << PRICE_BITS) * P)
    correction = ceil(high * UNIT * exp_up(PROB * factor * E / 256) / P)
    return [y + correction for y in column(E, idx, q, True, FIRST)]


@cache
def rows(E, s, t):
    return [
        a + b
        for a, b in zip(
            one(E, 0, F(10000 - s, 10000)), one(E, 1, F(10000 - t, 10000)), strict=True
        )
    ]


def improved():
    sharp = build(rows)
    combined = [
        min(sharp[min(i, len(sharp) - 1)], TABLE[min(i, len(TABLE) - 1)])
        for i in range(max(len(sharp), len(TABLE)))
    ]
    assert combined[-1] == 512 * UNIT and sorted(combined) == combined
    return combined


def main(emit):
    values = improved()
    data = "".join(f"{50 * j} {v}\n" for j, v in enumerate(values))
    if emit:
        emit.write_text(data)
    elif data != PATH.read_text():
        raise ValueError("conditional table has changed")
    for e in [
        45000,
        48000,
        49000,
        50000,
        51500,
        52000,
        53750,
        54000,
        55000,
        56000,
        58000,
        60000,
        65000,
        71000,
    ]:
        print(e, TABLE[e // 50], values[e // 50])
    for u in (490, 560, 975, 1000):
        j = max(i for i, p in enumerate(values) if p <= u * 10**6)
        print("price/1000", u, "last cap", j * 50, values[j])


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--emit", type=Path)
    main(p.parse_args().emit)
