import json
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import ceil
from pathlib import Path

from colex import check
from modes import ANGLES, PENALTY, PERIOD, SCALE, TILT, ceildiv, mode, power

START = 34000
STOP = 122500
UNIT = 10**9
FACTOR = F(832, 1000)
OFFSET = F(8, 1000)


def guide(e):
    a, b = divmod(e - 30000, 10000)
    schedule = (1870, 1992, 2067, 2119, 2160, 2194, 2224, 2254, 2281, 2292, 2292)
    y = schedule[a] * (10000 - b) + schedule[a + 1] * b
    return (TILT * y + 5000 * e) // (10000 * e)


@lru_cache(maxsize=2)
def modes(t):
    return [mode(t, k) for k in ANGLES]


def population(b):
    return power(SCALE + ceildiv(b, 1512), 372)


def rotated(b, peak, full):
    if not b or b > 1519 * peak:
        return full
    den = 1536 * peak
    other = population(b - 84 * peak // 5)
    return ceildiv((den - b) * full + b * other, den)


def price(e, t):
    amount = 0
    for kernel, g, peak, discount, _ in modes(t):
        b = e * g
        full = population(b)
        covered = min(rotated(b, peak, full), ceildiv(discount * full, SCALE))
        amount += kernel * covered
    return ceildiv(
        UNIT * 65536 * amount * TILT**496, PERIOD * SCALE**2 * (TILT + t) ** 496
    )


def levels():
    raw = Path("levels.json").read_bytes()
    assert (
        sha256(raw).hexdigest()
        == "dbd8d1cbe48cfd5024a973ed463507739ae2a909f0c505a4b3a7cf4027700d59"
    )
    table = json.loads(raw)
    assert len(table) == 2851 and table == sorted(table)
    return table


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
    costs = levels()
    rows = []
    tilts = set()
    for k in range(1 + STOP // 50):
        e = 50 * k
        t = 0
        active = costs[k]
        if e >= START:
            t = guide(e)
            active = min(active, price(e, t))
            tilts.add(t)
        zero = costs[max(0, k - 96)]
        margin = max(active, zero) - FACTOR * costs[k]
        rows.append((ceil(margin), e, t, active, zero, costs[k]))
    print("tilts", min(tilts), max(tilts), len(tilts), "angles", len(ANGLES))
    for j in range(0, STOP + 1, 10000):
        print(
            "maximum excess, energy, tilt, live, zero, level",
            *max(x for x in rows if j <= x[1] < j + 10000),
        )
    print(
        "samples",
        [
            (e, v)
            for _, e, t, v, z, c in rows
            if e in (35000, 45000, 50000, 55000, 60000, 80000, 100000, STOP)
        ],
    )
    print("worst", *max(rows))
    lost = F(1000421, 10**6) * (
        F(512 * len(tilts) * len(ANGLES), 2**PENALTY) * F(2**32 - 99, 2**32 - 99 * 129)
        + F(7, 2**19450)
    )
    print("selected exceptional ppb", ceil(lost * UNIT))
    assert max(rows)[0] <= UNIT * OFFSET


if __name__ == "__main__":
    main()
