from fractions import Fraction as F
from math import ceil, floor

from address_cost import BASE, partners
from budget import positions, row, whole
from digit_norm import exception
from few_prices import line
from four_windows import FLAT, individual, response
from gridtail import quote
from groups import physical
from hinge import earlier, whole_density
from paired_width import common
from partial_price import RATE, single
from payments import omitted
from retained_fee import prices, ten
from weighted_tail import PREPAID, RETRY, B
from window_prices import SCALE, SHARE
from window_rank import OBSERVATIONS

EXCLUDED = F(1836685, 10**11)


def fixed():
    yield row("23 whole groups", [whole("whole", physical(b)) for b in BASE])
    yield row(
        "14 partners",
        [(a * (FLAT - 1) / 2, b * (FLAT - 1) / 2) for a, b in positions()],
    )
    yield row(
        "four responses",
        [(a / 1000, d / 1000) for b in OBSERVATIONS for a, d in response(b)],
    )
    yield row("last six", [whole("half", physical(29)[4:])])
    yield row("first four", [prices(0)] * 4)
    yield row("exceptions", [(F(), F(4, SCALE))])


def block14(high):
    x, y, z = single()
    item = F(x, RATE), F(y + z, RATE)
    nine = whole("whole", (3,) * 9)
    if not high:
        return row("block 14, one projector", [nine, item])
    t, d = whole("whole", (3,), 6)
    h, k = (
        max(col) for col in zip(*(individual(b, SHARE) for b in (7, 8)), strict=True)
    )
    heavy = row("block 14, one omission", [nine, (t + 2 * h + omitted(3), d + 2 * k)])
    pair = row("block 14, two projectors", [whole("whole", (3,) * 8), item, item])
    return heavy, pair


def block15(high):
    share = SHARE * 3 / 10
    assert individual(8, share) == individual(9, share)
    x, y = individual(8, share)
    t, f = quote("whole", (3,), share)
    per = omitted(3) + 6 * t + 2 * x
    extra = 60 * earlier * whole_density * f / SHARE + 6 * y
    a, b, d = ten(high, per)
    r, s = whole("half", (3,), 10)
    assert a >= per + r and b >= s
    return row("block 15", [(a, b + d + extra)])


def main():
    assert not partners(14) & partners(15)
    assert PREPAID <= F(17923467, 10**12)
    assert common() <= F(441175, 10**12)
    assert exception() <= F(2147, 10**12)
    assert PREPAID + common() + exception() <= EXCLUDED
    q, s, l = line()
    pieces = list(fixed())
    for high in (False, True):
        print("native projection rank", "3 or 4" if high else "through 2")
        options = block14(high) if high else (block14(high),)
        charge = block15(high)
        for option in options:
            a, b = row("total", [*pieces, charge, option])
            a, b = (F(ceil(x * SCALE), SCALE) for x in (a, b))
            margin = q - s * (B + a)
            assert margin > 0
            print("net multiplier, billionths", floor(margin * SCALE))
            for m in (919375, 977330):
                right = l * RETRY * m / SCALE + s * b * SHARE
                v = right / margin
                total = v + EXCLUDED
                print(
                    "response, retained and total in billionths",
                    m,
                    ceil(v * SCALE),
                    ceil(total * SCALE),
                )
                assert total <= F(3742406 if m == 919375 else 3901284, SCALE)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
