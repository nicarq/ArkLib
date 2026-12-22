from fractions import Fraction as F
from math import ceil, floor

from address_cost import BASE, partners
from band_charges import FLAT, four, opening
from budget import positions, row, whole
from few_prices import line
from gridtail import quote
from groups import physical
from hinge import earlier, whole_density
from partial_price import RATE, single
from payments import omitted
from price_windows import individual, response
from weighted_list import loss
from weighted_tail import PREPAID, RETRY, B
from window_prices import SCALE, SHARE
from window_rank import OBSERVATIONS


def fixed():
    yield row("23 whole groups", [whole("whole", physical(b)) for b in BASE])
    yield row(
        "14 extra partners",
        [(a * (FLAT - 1) / 2, b * (FLAT - 1) / 2) for a, b in positions()],
    )
    yield row(
        "four responses",
        [(a / 1000, d / 1000) for b in OBSERVATIONS for a, d in response(b)],
    )
    yield row("block 14 nine", [whole("whole", (3,) * 9)])
    yield row("last six", [whole("half", physical(29)[4:])])
    yield row("first four", [four()])
    yield row("exceptions", [(F(), F(4, SCALE))])


def add14(high):
    if not high:
        a, b, d = single()
        return F(a, RATE), F(b + d, RATE)
    t, d = whole("whole", (3,), 6)
    x, y = (
        max(col) for col in zip(*(individual(b, SHARE) for b in (7, 8)), strict=True)
    )
    return t + 2 * x + omitted(3), d + 2 * y


def add15(high):
    share = SHARE * 3 / 10
    assert individual(8, share) == individual(9, share)
    x, y = individual(8, share)
    t, f = quote("whole", (3,), share)
    per = omitted(3) + 6 * t + 2 * x
    extra = 60 * earlier * whole_density * f / SHARE + 6 * y
    a, b, d, g = opening(high, per, extra)
    r, s = whole("half", (3,), 10)
    assert a >= per + r and b >= s
    return a, b + d + g


def main():
    assert not partners(14) & partners(15)
    assert PREPAID <= F(17923467, 10**12) and loss() <= F(441399, 10**12)
    assert SHARE == F(3982, 10**6)
    q, s, l = line()
    pieces = list(fixed())
    for high in (False, True):
        print("native projection rank", "3" if high else "at most 2")
        item14 = row("block 14 last", [add14(high)])
        item15 = row("block 15", [add15(high)])
        a, b = row("total", [*pieces, item14, item15])
        a, b = (F(ceil(x * SCALE), SCALE) for x in (a, b))
        margin = q - s * (B + a)
        assert margin > 0
        print("net multiplier, billionths", floor(margin * SCALE))
        for m in (919375, 977330):
            right = l * RETRY * m / SCALE + s * b * SHARE
            v = right / margin
            total = v + F(18364866, 10**12)
            assert total <= F(3781862 if m == 919375 else 3937927, SCALE)
            print(
                "response, right hand side in trillionths, retained and total in billionths",
                m,
                ceil(right * 10**12),
                ceil(v * SCALE),
                ceil(total * SCALE),
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
