from fractions import Fraction as F
from math import ceil, floor

from address_cost import BASE
from budget import MEAN, best, positions, row, whole
from column_curve import FACTOR, cost
from groups import physical
from joint_price import terms
from opening_cases import partner_fees, zero_terms
from partial_price import RATE, single
from response_rank import loss
from weighted_tail import PREPAID, RETRY, B, lines
from window_prices import SCALE, SHARE
from window_rank import OBSERVATIONS


def pieces():
    yield row("original 23", [whole("whole", physical(b)) for b in BASE])
    yield row(
        "fourteen partner increments",
        [(x * (FACTOR - 1) / 2, y * (FACTOR - 1) / 2) for x, y in positions()],
    )
    yield row(
        "four response groups",
        [
            (a / 1000, b / 1000)
            for r in OBSERVATIONS
            for a, b in terms(
                r,
                tuple(FACTOR if 10 * r + i in (98, 99) else 1 for i in range(10)),
                SHARE,
            )
        ],
    )
    one, two, three = single()
    yield row(
        "opening 14", [whole("whole", (3,) * 9), (F(one, RATE), F(two + three, RATE))]
    )
    yield row("last six", [whole("whole", physical(29)[4:])])
    yield row("last four", [cost()])
    yield row("exceptions", [(0, F(4, SCALE))])


def opening(d):
    if d == 2048:
        return whole("half", (3,) * 10)
    if d == 1024:
        per, fixed = partner_fees(1)
        a, b = whole("half", (3,))
        return per + 10 * a, fixed + 10 * b
    assert d == 0
    return zero_terms()


def main():
    assert FACTOR == F(3, 2)
    assert PREPAID < F(17923467, 10**12)
    assert loss() <= F(441473, 10**12)
    paid = F(17923467 + 441473, 10**12)
    print("selected exclusions in trillionths", paid * 10**12)
    print("coefficient of v, coefficient of share, sum in billionths")
    common = list(pieces())
    for d in (2048, 1024, 0):
        x, y = row(f"early rank at least {d}", [*common, opening(d)])
        a, b = (F(ceil(t * SCALE), SCALE) for t in (x, y))
        v, i, k, t, q, s = best(a, b)
        margin = q - s * (B + a)
        assert margin > 0 and margin * v >= MEAN * RETRY + s * b * SHARE
        prob = v + paid
        print("line", i, k, t, q, s)
        print(
            "net margin down, right side up in trillionths",
            floor(margin * 10**12),
            ceil((MEAN * RETRY + s * b * SHARE) * 10**12),
        )
        print(
            "retained and total bounds in billionths",
            ceil(v * SCALE),
            ceil(prob * SCALE),
        )
        w = F(4, 1000) - paid
        mean = max(
            ((u - z * (B + a)) * w - z * b * SHARE) / RETRY for u, z, *_ in lines()
        )
        print("sufficient retained mean in billionths", floor(mean * SCALE))
        assert (
            prob < F(4, 1000)
            and ceil(prob * SCALE) == {0: 3839219, 1024: 2315717, 2048: 1752952}[d]
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
