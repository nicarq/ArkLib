import sys
from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "lowcost"), str(ROOT / "digits")]
from singlelow import Q, bias, collision, radical
from spectrum import GRID, cos

LOWER = F(19, 25)
TOP = F(91, 100)
DENSITY = F(2**32, Q) ** 512


def amplitude(phases, size):
    terms = list(phases)
    upper = sum(cos(32 * (x - y))[1] for x in terms for y in terms)
    return radical(F(upper, size**2 * GRID))


def word_check():
    for t in range(16):
        if t:
            assert amplitude((x * t for x in range(-4, 4)), 8) <= F(642, 1000)
            assert amplitude((x * t for x in range(-4, 0)), 8) + F(1, 8) <= LOWER
        for c in range(1, 16):
            block = amplitude((j * c for j in range(4)), 4)
            assert block <= TOP
            assert block * amplitude([0, c + 8], 8) <= F(63, 1000)
            if t:
                for s in (0, 1):
                    phase = (x * t + c * (x < s) for x in range(-4, 4))
                    assert block * amplitude(phase, 8) <= F(683, 1000)
    assert F(683, 1000) <= LOWER * TOP
    assert F(683, 1000) * F(642, 1000) / LOWER + F(63, 1000) <= LOWER * TOP
    print("word coefficients checked for 16 residues and both zero-digit choices")


def atom(bits):
    j = (bits + 1) // 2
    if j > 31:
        return 0
    return comb(2 * j, j) * comb(128 - 2 * j, 31 - j)


@cache
def rank_mass(free):
    return min(F(1), F(sum(comb(free, w) * atom(w) for w in range(free + 1)), 2**196))


def even_sum(q):
    x, y = LOWER**q, TOP**q
    return ((1 + x) ** 112 * (1 + y) ** 16 + (1 - x) ** 112 * (1 - y) ** 16) / 2


def lane_bound(q, slots):
    second = DENSITY * collision(121) * even_sum(q)
    cost = radical(second) if slots == 1 else second
    return min(cost, bias(slots))


def integrated(slots):
    assert slots in (1, 2)
    assert all(atom(w) >= atom(w + 1) for w in range(128))
    prev = F(1)
    total = F(0)
    for q in range(1, 17):
        mass = min(F(1), comb(16, q) * rank_mass(8 * q))
        value = lane_bound(q, slots)
        assert value <= prev
        next_value = lane_bound(q + 1, slots) if q < 16 else F(0)
        total += mass * (value - next_value)
        prev = value
    parity = DENSITY * collision(121)
    return max(total, radical(parity) if slots == 1 else parity)


def main():
    word_check()
    for slots, old in [(1, 4), (2, 8)]:
        eps = integrated(slots)
        print("slots, ceiling in 10^-30, previous slot budget", slots, ceil(eps * 10**30), old)
        assert eps < bias(old)


if __name__ == "__main__":
    main()
