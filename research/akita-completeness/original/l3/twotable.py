from functools import cache
from math import ceil
from pathlib import Path

from certificate import PROB, F, K, P, column, exp_up
from spectrum import prices
from table import build
from tiles import TABLE, UNIT

assert __debug__
allowed = prices()


def one(E, s, q):
    assert q in allowed
    g = F(4) / (1 + q) ** 2
    c = PROB * ((q ** (-16) + q**16) / 2 - 1) / 256
    t = 496 if s == 0 else 529
    d = UNIT * 65536 * q**t * 5 * K * F(9, 65536) * exp_up(c * E) / P**2
    return [ceil(g * (x + d)) for x in column(E, s, q, True, 40)]


@cache
def rows(E, s, t):
    return [
        x + y
        for x, y in zip(
            one(E, 0, F(10000 - s, 10000)), one(E, 1, F(10000 - t, 10000)), strict=True
        )
    ]


def make():
    R = build(rows)
    out = [
        min(TABLE[min(i, len(TABLE) - 1)], R[min(i, len(R) - 1)])
        for i in range(max(len(R), len(TABLE)))
    ]
    assert out == sorted(out) and out[-1] == 512 * UNIT
    return out


if __name__ == "__main__":
    T = make()
    for e in [
        45000,
        48000,
        50000,
        51500,
        52000,
        53750,
        54000,
        55000,
        56000,
        58000,
        60000,
    ]:
        print(e, T[e // 50], TABLE[e // 50])
    print("cap", max(i for i, x in enumerate(T) if 40 * x <= 39 * UNIT) * 50)
    assert Path(__file__).with_name("two.txt").read_text() == "".join(
        f"{i * 50} {x}\n" for i, x in enumerate(T)
    )
