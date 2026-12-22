from fractions import Fraction as F
from functools import cache
from math import ceil, floor

from address_cost import BASE
from budget import positions, row, whole
from coefficients import CHARGES, COUNTS, RATE, guides, intercepts
from column_curve import FACTOR, cost
from gridtail import quote
from groups import CELLS, REF, TARIFF, physical
from hinge import earlier, whole_density
from joint_price import terms
from live_labels import POWERS, WINDOWS
from opening_cases import zero_terms
from partial_price import RATE as UNIT
from partial_price import single
from payments import omitted
from response_rank import loss
from weighted_tail import PREPAID, RETRY, B
from window_prices import SCALE, SHARE
from window_rank import OBSERVATIONS, projection

PLAN = {
    (6, 1): (-2439383, 15989682, 4681075, 88),
    (6, 2): (-3707391, 18870870, 8019523, 185),
    (6, 3): (-3633515, 18039717, 7894048, 186),
    (7, 3): (-4082931, 20388540, 6339274, 557),
    (8, 3): (-4080693, 20390409, 6299919, 582),
    (9, 0): (-6650815, 41835537, 9287324, 656),
    (9, 3): (-4080693, 20390409, 6299919, 582),
    (0, 3): (-3977553, 21416442, 5925420, 736),
}


@cache
def coefficients(b, i):
    a, r, c, d = PLAN[b, i]
    assert r >= 0 and c >= 0 and d >= 0
    assert len(TARIFF[i]) == 14337
    for u, z in enumerate(TARIFF[i], start=-4816):
        assert (
            100 * (1000 * z - REF[i]) * 400**6
            <= a * 400**6 + r * u * 400**5 + c * u * u * 400**4 + d * u**6
        )
    den = 100 * 1000 * 512 * CELLS[i]
    return tuple(F(x, den) for x in (a, r, c, d))


@cache
def risks(b):
    out = []
    for k, j in ((1, 0), (2, 2 if b == 6 else 1)):
        width = 2048 // k + OBSERVATIONS[b]
        s, c, a, d = projection(WINDOWS[j], width, k, F(2) ** POWERS[j])
        print(
            "block, k, width, minor, projector, bias in units 2^-80",
            b,
            k,
            width,
            s,
            c,
            ceil((a + d) * 2**80),
        )
        out.append(a + d)
    return tuple(out)


def response(b):
    multipliers = tuple(FACTOR if 10 * b + i in (98, 99) else 1 for i in range(10))
    return terms(b, multipliers, SHARE, risks(b), lambda i: coefficients(b, i))


def single_terms(b, j):
    assert b in (8, 9) and physical(b)[j] == 3
    return terms(
        b,
        tuple(int(i == j) for i in range(10)),
        SHARE * F(3, 10),
        risks(b),
        lambda i: coefficients(0, 3),
    )


def partners():
    tests = [single_terms(*divmod(i, 10)) for i in range(86, 96)]
    assert all(t == tests[0] for t in tests)
    a, b = map(sum, zip(*tests[0], strict=True))
    t, f = quote("whole", (3,), SHARE * F(3, 10))
    per = omitted(3) + 6 * t + 2 * a / 1000
    extra = 60 * earlier * whole_density * f / SHARE + 6 * b / 1000
    print(
        "per omission and total extra, billionths",
        ceil(per * SCALE),
        ceil(extra * SCALE),
    )
    return per, extra


def price():
    yield row("23 original groups", [whole("whole", physical(b)) for b in BASE])
    yield row(
        "14 partners",
        [(x * (FACTOR - 1) / 2, y * (FACTOR - 1) / 2) for x, y in positions()],
    )
    yield row(
        "four responses",
        [(a / 1000, d / 1000) for b in OBSERVATIONS for a, d in response(b)],
    )
    a, b, d = single()
    yield row("block 14", [whole("whole", (3,) * 9), (F(a, UNIT), F(b + d, UNIT))])
    yield row("block 15", [zero_terms(partners())])
    yield row("last six", [whole("half", physical(29)[4:])])
    yield row("last four", [cost()])
    yield row("exceptions", [(F(), F(4, SCALE))])


def line():
    tables, _ = guides()
    assert CHARGES == (518, 257, 281, 270, 347)
    fees = [
        intercepts(item, i, 64 * 10**6, 79548 * 10**5) for i, item in enumerate(tables)
    ]
    q = RATE - F(sum(n * f for n, f in zip(COUNTS, fees, strict=True)), 512 * 10**10)
    print("intercepts in 10^-10, net", fees, q)
    return q, F(79548, 100000), F(64, 100)


def main():
    assert PREPAID <= F(17923467, 10**12) and loss() <= F(441473, 10**12)
    assert SHARE == F(3982, 10**6) and FACTOR == F(3, 2)
    q, s, l = line()
    a, b = row("total", list(price()))
    a, b = (F(ceil(x * SCALE), SCALE) for x in (a, b))
    margin = q - s * (B + a)
    assert margin > 0
    print("net multiplier, billionths", floor(margin * SCALE))
    for m in (919375, 977330):
        right = l * RETRY * m / SCALE + s * b * SHARE
        v = right / margin
        total = v + F(18364940, 10**12)
        print(
            "response, right hand side in trillionths, retained and total in billionths",
            m,
            ceil(right * 10**12),
            ceil(v * SCALE),
            ceil(total * SCALE),
        )
        assert total <= F(4, 1000)
    assert coefficients.cache_info().currsize == len(PLAN)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
