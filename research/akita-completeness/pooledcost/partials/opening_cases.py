from fractions import Fraction as F
from functools import cache
from math import ceil, floor

from address_cost import NATIVE, ORDINARY, SLOTS, both, group, partners
from gridtail import quote
from groups import physical
from hinge import earlier, whole_density
from partial_price import RATE, WIDTHS, case, single
from payments import omitted
from phase_cost import COMMON, Q
from weighted_tail import limit
from window_prices import MINIMUM, SCALE, SHARE, choice
from window_rank import CAPS, OBSERVATIONS, PROFILES

BINARY = 2 * (255 + 127)
TOTAL = NATIVE + ORDINARY + BINARY
OMIT = 2450


def first_readings():
    high = 2**8192 * both(2048, NATIVE + ORDINARY + 255)
    assert high < F(1, 2**9000)
    assert Q**128 * (16**7000 + 2**8192 * 16 ** (4800 + 255)) * 10 * 2**60 < Q**1024
    assert 7000 + 4800 > NATIVE + ORDINARY + 1024
    print("two-half readout loss exponents at 1024 and 2048", 60, 9000)


def regular():
    nine = group("whole", (3,) * 9)
    one = F(sum(single()), RATE)
    print(
        "block 14 group and last position in billionths",
        ceil(nine * SCALE),
        ceil(one * SCALE),
    )
    return nine + one


def assignment():
    a = partners(15)
    for t in range(150, 160):
        assert {u for u in range(t % 64, 300, 64) if u != t} == {
            t - 128,
            t - 64,
            t + 64,
            t + 128,
        }
    assert len(a) == 40 and {u // 10 for u in a if u // 10 in OBSERVATIONS} == {8, 9}
    assert all(u // 10 in (*SLOTS, 21, 22, 27, 28) for u in a if u // 10 not in (8, 9))
    for u in a:
        assert physical(u // 10)[u % 10] == 3


def response(position):
    total = 0
    for b, count in [(8, 4), (9, 6)]:
        table = {0: 0}
        for _ in range(count):
            out = {}
            for y, prior in table.items():
                for lower, cap in zip(MINIMUM, CAPS, strict=True):
                    if lower + y <= NATIVE + OBSERVATIONS[b]:
                        out[y + lower] = max(
                            out.get(y + lower, 0), prior + choice(3, cap)[position]
                        )
            table = out
        total += max(table.values())
    return F(total, RATE)


@cache
def partner_fees(k):
    threshold, fee = quote("whole", (3,), SHARE * k / 10)
    top = max(
        choice(3, cap)[0]
        for cap, lower in zip(CAPS, MINIMUM, strict=True)
        if lower <= 4862
    )
    per = omitted(3) + 6 * threshold + 2 * F(top, RATE)
    fixed = 60 * earlier * whole_density * fee / SHARE + 2 * sum(
        response(j) for j in range(1, 2 + len(PROFILES))
    )
    print(
        "omission cap, per omission and all partner remainders in billionths",
        k,
        ceil(per * SCALE),
        ceil(fixed * SCALE),
    )
    return per, fixed


def zero_terms(fees=None):
    threshold, extra = partner_fees(3) if fees is None else fees
    limits = [cap for cap in WIDTHS if cap <= OMIT]
    assert TOTAL < 4 * (OMIT + 1)
    print("zero-rank total width and cap", TOTAL, OMIT)
    columns = []
    for k in range(3):
        table = {0: 0}
        options = [
            (m, F(case(z)[k], RATE))
            for m, z in zip([0] + [v + 1 for v in limits[:-1]], limits, strict=True)
        ]
        options.append((OMIT + 1, threshold if k == 0 else F(0)))
        for _ in range(10):
            out = {}
            for y, a in table.items():
                for m, x in options:
                    if m + y <= TOTAL:
                        out[m + y] = max(out.get(m + y, 0), x + a)
            table = out
        columns.append(max(table.values()))
    print(
        "zero-rank thresholds, conditional means, fixed-frequency charges in billionths",
        *(ceil(v * SCALE) for v in columns),
    )
    half, fee = quote("half", (3,), SHARE)
    assert columns[0] >= threshold + 10 * half
    assert columns[1] >= 10 * earlier * whole_density * fee / SHARE
    return columns[0], columns[1] + columns[2] + extra


def zero():
    return sum(zero_terms())


def main():
    first_readings()
    assert (
        earlier * 1000 * (2 * COMMON + F(1, 2**64) + F(1, 2**60) + F(1, 2**9000))
        < SHARE / SCALE
    )
    assignment()
    base = F(72939685 + 83961038 + 2, SCALE) + regular()
    per, extra = partner_fees(1)
    split = 10 * group("half", (3,)) + per + extra
    easy = group("half", (3,) * 10)
    no = zero()
    for d, x in ((2048, easy), (1024, split), (0, no)):
        cap, *line = limit(F(919375, SCALE), base + x)
        assert cap >= F({0: 38089, 1024: 196203, 2048: 279208}[d], 10**6)
        print(
            "early rank, charge in billionths, last ten score cutoff in millionths and line",
            d,
            ceil(SCALE * x),
            floor(10**6 * cap),
            *line,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
