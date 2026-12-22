import os
from fractions import Fraction as F
from functools import cache
from math import ceil, floor
from pathlib import Path

from basket import BILLION, SCHEDULES, alternatives, block, costs, grid, responses
from choices import DELTA, EXCEPTION, RESERVE, RETRY, B
from direct import lines

PPB = F(1, BILLION)
DROP = 281 * PPB + F(1, 2**76)
PREPAID = EXCEPTION + DROP + RETRY * DELTA
TARGET = RESERVE - PREPAID
MICRO = 10**6


@cache
def best(b, n, share):
    return max(t + f / TARGET for t, f in alternatives(b, n, share))


def price(share, n):
    _, _, whole, window, _, ratio = costs(share)
    fixed = sum(
        block(b, 10, share)[0]
        for b, kind, _ in grid
        if b not in responses and kind == "whole"
    )
    fixed += (whole + window + 140 * PPB * max(1, ratio)) / TARGET
    schedules = [set()] if n == 198 else SCHEDULES
    return fixed + max(
        sum(best(b, 8 if b in extra else 6, share) for b in responses)
        for extra in schedules
    )


def limit(mean, tau):
    return max(
        ((q - RETRY * mean / TARGET) / a - B - tau, i, k, t)
        for q, a, i, k, t in lines()
    )


def report(n):
    share = F(3800, MICRO)
    exact = price(share, n)
    tau = F(ceil(exact * MICRO), MICRO)
    print(
        "images, share and effective threshold in millionths",
        n,
        int(share * MICRO),
        int(tau * MICRO),
    )
    print(
        "s in thousandths, line and scales, coefficient millionths, sufficient combined mean ppb"
    )
    for j in range(0, 351, 25):
        s = F(j, 1000)
        d, a, i, k, t = max(
            (q - a * (B + s + tau), a, i, k, t) for q, a, i, k, t in lines()
        )
        assert d > 0
        print(j, i, k, t, ceil(a * MICRO / RETRY), floor(d * TARGET * BILLION / RETRY))
    print(
        "profile, mean ppb, threshold millionths, line and scales, sufficient excess over .150 ppb"
    )
    table = Path(os.environ["SRC"]) / "pooledcost/activity/cert/summary.log"
    for row in table.read_text().splitlines():
        _, label, raw, *_ = row.split()
        mean = int(raw) * PPB
        cap, i, k, t = limit(mean, tau)
        cut = floor(cap * MICRO)
        ((q, a),) = [(q, a) for q, a, u, v, w in lines() if (i, k, t) == (u, v, w)]
        assert 0 < RETRY * mean <= TARGET * (q - a * (B + tau + F(cut, MICRO)))
        print(
            label,
            raw,
            cut,
            i,
            k,
            t,
            max(-1, floor((cap - F(150, 1000)) * TARGET * BILLION)),
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n in (198, 208):
        report(n)
