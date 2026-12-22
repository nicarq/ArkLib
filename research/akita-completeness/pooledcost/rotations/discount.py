import json
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, floor
from pathlib import Path

from offers import CELLS, CHARGES, COUNTS, LIMIT, PAIRS, PRICE, RATE

from columns import FACTOR, OFFSET, STOP, UNIT, levels

CUT = F(839, 1000)
EPS = F(2306, UNIT)
B = F(19190611, 32000000)
REF = (1130349, 480483, 485833, 465368, 1262333)
RETRY = F(200, 199)
DELTA = F(1, 65536)
RESERVE = F(1, 250)


def high_levels():
    table = levels()
    mult = min(F(t, 100) for t, a in PAIRS)
    assert mult == F(1, 4)
    for i in range(4):
        base = 19264 + 600 + 4816 * (i < 2) + 224 * (i in (1, 2))

        def gap(k, i=i, base=base):
            response = 50 * k - 49 - base - CELLS[i] * LIMIT
            assert response > 0
            return FACTOR * mult * CHARGES[i] * response**6 / PRICE - F(table[k], UNIT)

        minimum, k = min((gap(k), k) for k in range(STOP // 50 + 1, len(table)))
        assert minimum >= 0
        print("large class", i, "tightest level", k, "surplus", floor(minimum))
    lo = STOP - 38752 - LIMIT
    assert lo > 0
    first = 50 * (lo // 50) + 1
    response = first + 4 * 4816 - 600 - CELLS[4] * LIMIT
    assert response > 0
    price = FACTOR * mult * CHARGES[4] * response**6 / PRICE
    raw = Path("quotes.json").read_bytes()
    assert (
        sha256(raw).hexdigest()
        == "20e93cb9bf403c24c8bc3e2f67556d7289e0b1731407f85ae2a0a8c7fc594dd5"
    )
    quotes = json.loads(raw)
    assert len(quotes) == 24
    surrogate = max(row[1][0] for row in quotes)
    assert surrogate <= 16384 and price >= 512 + FACTOR
    print("surrogate point ticks", surrogate)
    print("point class first-large", first, "sixth floor", floor(price))


def packing():
    start = 3312 + 162 * 8
    end = 3312 + 226 * 8
    assert start == 9 * 512 and end == 10 * 512
    assert [u // 10 for u in range(162, 226)] == sorted(
        [16] * 8 + [j for j in range(17, 22) for _ in range(10)] + [22] * 6
    )
    raw = Path("offers.json").read_bytes()
    assert (
        sha256(raw).hexdigest()
        == "9cc70d36def21a375c2efd5c402611cacd84c173484f0d186e3682249e98623c"
    )
    prices = json.loads(raw)
    for i, v in enumerate(REF):
        assert prices[i][4816] * 1000 <= v
    assert B == F(sum(n * v for n, v in zip(COUNTS, REF, strict=True)), 512 * 10**6)
    print(
        "row 9",
        start,
        end,
        "zero alternatives in thousandths",
        *(p[4816] for p in prices),
    )


def bridge():
    assert RATE**4096 <= DELTA
    assert CUT * (RATE - OFFSET) >= RATE * FACTOR
    print("fee scale", CUT, "selected exceptional ppb", EPS * UNIT)
    allowance = (RESERVE - EPS) / RETRY - DELTA
    print("both fees sufficient ppb", floor(allowance * UNIT))
    for u, a, k, lost in (
        (F(1), 600, 884671, 360),
        (F(3, 4), 600, 841939, 469),
        (F(1), 700, 2532355, 452),
        (F(1), 720, 3177104, 499),
    ):
        v = CUT * u
        cost = F(lost, UNIT) + CUT * F(k - lost, UNIT)
        free = F(23, 50) * (1 - v) / CUT + u * F(a, 1000) - B
        print(
            "share",
            v,
            "center",
            a,
            "cost ppb",
            ceil(cost * UNIT),
            "residual free through millionths",
            floor(free * 10**6),
            "budget ppb",
            floor(allowance * UNIT) - ceil(cost * UNIT),
        )
    assert F(161, 1000) == 1 - CUT
    assert (F(23, 50) * (1 - CUT) / CUT + F(3, 5) - B) >= F(88, 1000)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    packing()
    high_levels()
    bridge()


if __name__ == "__main__":
    main()
