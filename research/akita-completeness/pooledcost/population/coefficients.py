from fractions import Fraction as F
from hashlib import sha256
from math import ceil, floor
from pathlib import Path

from finite import CAP
from groups import TARIFF
from offers import (
    CELLS,
    CHARGES,
    COUNTS,
    LIMIT,
    PAIRS,
    PRICE,
    RATE,
    hull,
    intercept,
    schedules,
    verify_curve,
)

from columns import UNIT, levels
from reference import whole

MILLI = 1000
POINT = 773
KEEP = 997
DENOM = 10000 * MILLI**2
PALETTE = (
    (755, 850),
    (765, 785),
    (775, 735),
    (785, 690),
    (795, 655),
    (805, 625),
    (813, 602),
    (820, 585),
    (830, 563),
    (839, 543),
    (850, 521),
    (875, 480),
    (900, 445),
    (950, 382),
    (1000, 340),
)


def energy_loss():
    q = 2**32 - 99
    tail = F(sum(whole[CAP + 1 :]), sum(whole))
    loss = F(1000421, 10**6) * 512 * F(q, q - 128 * 99) * tail
    assert loss * UNIT <= 1 and CAP >= 4816
    print("designated maximum and extra loss in trillionths", CAP, ceil(loss * 10**12))


def polygon(i, lines):
    nums, den, slopes = lines
    m = CELLS[i]
    n = m - 1
    start = m * CAP
    end = n * LIMIT + CAP
    a = nums[: start + 1]
    b = den[: start + 1]
    for s in range(start + 1, end):
        x, r = divmod(m * (s - CAP), n)
        a.append(nums[start] * den[x] + (n * nums[x] + r * slopes[x]) * den[start])
        b.append(m * den[x] * den[start])
    a.append(nums[start] * den[-1] + n * nums[-1] * den[start])
    b.append(m * den[-1] * den[start])
    assert len(a) == len(b) == end + 1
    up = [v * d - u * e for u, v, d, e in zip(a, a[1:], b, b[1:])]
    assert min(up) >= 0 and min(b) > 0
    assert all(y * b[x + 2] <= up[x + 1] * b[x] for x, y in enumerate(up[:-1]))
    return a, b, up


def guides():
    raw = Path("population.txt").read_bytes()
    assert (
        sha256(raw).hexdigest()
        == "7800bfb2551aa19c61d8fd2208117e8be8303b076c6d7dd87fab860b13319281"
    )
    prices = list(map(int, raw.split()))
    old = levels()
    assert len(prices) == len(old) and all(
        0 <= x <= y for x, y in zip(prices, old, strict=True)
    )
    upper = []
    top = 0
    for x, y in zip(prices, old, strict=True):
        top = max(top, MILLI * x - POINT * y)
        upper.append(top * (PRICE // (MILLI * UNIT)))
    inputs = []
    totals = [0] * len(PAIRS)
    for i, steps in enumerate(schedules()):
        lines = hull(i, TARIFF[i])
        for j, (l, a) in enumerate(PAIRS):
            totals[j] += COUNTS[i] * intercept(i, steps, lines, l, a)
        if i != 4:
            curve = [
                (t, p * (PRICE // UNIT))
                for (t, _), p in zip(steps, prices, strict=True)
            ]
        else:
            assert steps[0][1] <= PRICE and steps[1389][0] == 69401 + 4 * 4816 - 600
            curve = [
                (t, POINT * y // MILLI + upper[(38752 + 50 * k + 14336 + 49) // 50])
                for k, (t, y) in enumerate(steps[:1389])
            ]
            assert all(POINT * y % MILLI == 0 for t, y in steps)
            curve.append((steps[1389][0], 513 * PRICE))
        inputs.append((curve, *polygon(i, lines)))
    rates = [
        (F(l, 100), F(a, 10000), RATE - F(t, 512 * 10**10))
        for (l, a), t in zip(PAIRS, totals, strict=True)
    ]
    verify_curve(rates)
    assert sum(COUNTS) == 512
    return inputs, rates


def intercepts(info, i, moment, scale):
    steps, nums, den, up = info
    x = 0
    worst = 0
    c = CHARGES[i] * moment * 100
    for t, y in steps:
        while (
            x < len(up)
            and t > x
            and scale * up[x]
            < c * den[x] * den[x + 1] * ((t - x) ** 6 - (t - x - 1) ** 6)
        ):
            x += 1
        d = max(0, t - x)
        if x:
            assert scale * up[x - 1] <= c * den[x - 1] * den[x] * (
                max(0, t - x + 1) ** 6 - d**6
            )
        if x < len(up):
            assert scale * up[x] >= c * den[x] * den[x + 1] * (
                d**6 - max(0, d - 1) ** 6
            )
        worst = max(worst, DENOM * y - scale * nums[x] // den[x] - c * d**6)
    return ceil(F(worst * 10**10, DENOM * PRICE))


def certify():
    energy_loss()
    inputs, rates = guides()
    assert KEEP <= MILLI
    for image, response in PALETTE:
        floors = []
        for (l, a), (_, _, d) in zip(PAIRS, rates, strict=True):
            bill = sum(
                n * intercepts(row, i, l * response * KEEP, a * image * KEEP)
                for i, (n, row) in enumerate(zip(COUNTS, inputs, strict=True))
            )
            net = RATE - F(bill, 512 * 10**10)
            floors.append(floor(UNIT * (net - KEEP * d / MILLI)))
        print(
            "image, response per thousand and nine margins in billionths",
            image,
            response,
            *floors,
            flush=True,
        )
        assert min(floors) >= 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    certify()
