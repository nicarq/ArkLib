import csv
import json
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, floor
from pathlib import Path

from retune import DELTA, requests

FEE = F(1000421, 995000)
EPS = F(205, 10**12)
GOAL = F(1, 250)
PPB = 10**9
DEN = 10**12
ORIGINAL = (4272, 3314, 2350, 1380, 406)


def reports():
    raw = Path("risks.json").read_bytes()
    assert (
        sha256(raw).hexdigest()
        == "bae43569f7243d26fe82d2fc984cdde237fb4907e7336a363b84c6857b8f7736"
    )
    for row, (x, y) in zip(json.loads(raw), requests(), strict=True):
        a, b, *cuts = row
        assert F(a) == x and F(b) == y and len(cuts) == len(ORIGINAL)
        gap = min(z - 1000 * c for z, c in zip(cuts, ORIGINAL, strict=True))
        yield y, gap


def claims():
    for line in Path(__file__).with_name("picks.txt").read_text().splitlines():
        step, *items = map(int, line.split())
        fees = list(zip(items[::2], items[1::2], strict=True))
        assert all(amount >= 0 for _, amount in fees)
        yield step, fees


def weight(gap, fees, centers):
    return (
        sum(
            amount
            if center == -1
            else amount * F(max(0, gap - 1000 * center), centers[center]) ** 4
            for center, amount in fees
        )
        / DEN
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with Path("curve.csv").open() as file:
        centers = {
            int(row["center"]): int(row["thousandth_upper"])
            for row in csv.DictReader(file)
        }
    assert len(centers) == 83 and min(centers.values()) >= 1
    rows = list(reports())
    for boost, fees in claims():
        cost = F(sum(v for _, v in fees), DEN)
        need = max(y - weight(x - 1000 * boost, fees, centers) for y, x in rows)
        assert need <= DELTA, (boost, need)
        cap = EPS + FEE * (DELTA + cost)
        reserve = floor(PPB * (GOAL - cap) / FEE)
        assert reserve >= 0 and cap + FEE * F(reserve, PPB) <= GOAL < cap + FEE * F(
            reserve + 1, PPB
        )
        print(
            "boost, fee (1e-12), joint ppb, reserve ppb, tests",
            boost,
            int(cost * DEN),
            ceil(PPB * cap),
            reserve,
            *[x + boost for x in ORIGINAL],
        )


if __name__ == "__main__":
    main()
