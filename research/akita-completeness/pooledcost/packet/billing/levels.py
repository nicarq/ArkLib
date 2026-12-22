from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import ceil

import activity_price
from endpoints import CAP, FACTOR, LIP
from guide import LINE, envelope, up
from transfer import SELECT, overflow, t1_densities
from universal import high_active, tailcap

assert __debug__
SIZES = (
    259000,
    273000,
    287000,
    373000,
    380000,
    450000,
    480000,
    495000,
    588000,
    595000,
    695000,
)
RANGE = (0, *SIZES)
COUNTS = {380000: 13, 480000: 13, 495000: 27, 588000: 13, 595000: 27, 695000: 27}
NEG = tuple(-h for h in sorted(COUNTS))
DECREASE = 3963


@cache
def occupancy(A, p):
    t = 0
    u = 0
    d = len({r % 4 for r in A})
    for j in range(p, 30720, 512):
        if j < 12288:
            u += 224 * (0, 4, 6, 7, 8)[d] ** 2 if j // 16 % 3 == 2 else 14336
        elif j < 29888:
            r = (j - 12288) // 32 if j < 15808 else (j - 15808) // 128
            if r in (109,) or r % 8 in A:
                if 15808 <= j < 29696:
                    u += 8200
                    t += 1
                else:
                    u += 14336
        else:
            u += tailcap(j - 29696)[0]
    h = next(
        h
        for h in SIZES
        if h >= u and COUNTS.get(h, 0) == (27 if t >= 27 else 13 if t else 0)
    )
    return h, high_active(A, p)


def activate():
    activity_price.RANGE = RANGE
    activity_price.activity = occupancy


def coeff(h):
    m = 296 + up(1286 * abs(h), 10**6)
    s = ceil(Q(189, 155) * (11 + Q(112 * max(0, h), 100000)))
    return m, s


@cache
def packet():
    x = Q(1, 8)
    vals = set()
    while x < 2048:
        vals.add(x)
        x *= Q(9, 8)
    for h in (*RANGE, *NEG):
        m, s = coeff(h)
        vals.add(Q(CAP - m, s))
    return sorted(vals)


@cache
def high(h):
    m, s = coeff(h)
    lines = [(CAP, 0)]
    for a in packet():
        b = 1 / (4 * a)
        z = 27 * FACTOR**4 / (256 * a**3)
        lines.extend(
            [
                (max(0, ceil(m + s * (a - b))), ceil(s * b * LINE)),
                (min(CAP, ceil(m + s * a)), ceil(s * z * LINE)),
            ]
        )
    return envelope(lines)


@cache
def fee(h):
    m, s = coeff(h)
    return ceil(LIP * 27 * (s * FACTOR) ** 4 / (256 * (CAP - m) ** 3))


def verify():
    grid = range(-8, 8)
    q = 2**32 - 99
    density = Q(2**32, q) ** 128
    mu = Q(sum(grid), 16)
    assert mu == -Q(1, 2) and sum((v - mu) ** 3 for v in grid) == 0
    var = sum((v - mu) ** 2 for v in grid) / 16
    assert var == Q(85, 4) and sum((v - mu) ** 4 for v in grid) / 16 <= 3 * var**2
    value = 224 * var
    assert (
        density * (2 * value**2 + 4 * 56 * value + 64 * 56**2)
        <= (8 * (4817 - DECREASE)) ** 2
    )
    assert density * 4816 <= 4817
    print("single T1", 4817, 4817 - DECREASE)
    reserve = (
        t1_densities()
        + Q(204, 10**12)
        + SELECT
        * (
            max(overflow(d) for d in (1, 2, 3, 4))
            + 3 * Q(1, 2**128)
            + 218 * Q(1, 2**289)
            + Q(1, 2**244)
            + 8 * Q(1, 2**199)
            + 3 * Q(1, 2**95)
            + Q(1, 2**44000)
        )
    )
    assert reserve <= Q(220, 10**12)
    print("exception ceiling in 10^-18", ceil(reserve * 10**18))
    for a, b, c in product(range(-8, 8), repeat=3):
        z = a + 16 * b + 256 * c
        for k in (4, 6, 7, 8):
            assert abs(c) <= k or abs(z) >= 256 * k + 120
    for h in (*RANGE, *NEG):
        m, s = coeff(h)
        assert m >= 296 + Q(1286 * abs(h), 10**6)
        assert s >= Q(189, 155) * (Q(14 * 8 * max(h, 0), 10**5) + 11)
        assert Q(CAP - m, s) in packet()
        assert high(h)[0] == (0, CAP)
        assert fee(h) >= LIP * Q(27, 256) * (s * FACTOR) ** 4 / (CAP - m) ** 3
    seen = {h: set() for h in SIZES}
    for mask in range(1, 256):
        A = tuple(r for r in range(8) if mask >> r & 1)
        d = len({r % 4 for r in A})
        assert sum(r % 8 in A for r in range(109)) + 1 <= (0, 29, 56, 83, 110)[d]
        for p in range(512):
            h, mean = occupancy(A, p)
            n = 0
            caps = 0
            for k in range(60):
                i = p + 512 * k
                if i < 12288:
                    caps += 224 * ((4, 6, 7, 8)[d - 1] if i % 48 >= 32 else 8) ** 2
                elif i < 29888:
                    r = (i - 12288) // 32 if i < 15808 else (i - 15808) // 128
                    if r != 109 and r % 8 not in A:
                        continue
                    is_live = 15808 <= i < 29696
                    caps += 8200 if is_live else 14336
                    n += int(is_live)
                elif i < 30536:
                    caps += 224 if 30128 <= i < 30448 or 30464 <= i < 30528 else 14336
            assert 0 <= mean - n * DECREASE <= mean <= h and caps <= h
            seen[h].add(n)
            assert n >= COUNTS.get(h, 0)
    print("caps and T1 counts", seen)


if __name__ == "__main__":
    verify()
