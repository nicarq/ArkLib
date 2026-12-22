import sys
from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from slot_bound import Q, LOWER, TOP, rank_mass, radical
from tailsingle import absolute, loss, reference

DENSITY = F(2**32, Q) ** 255


def indices():
    for b in range(8):
        start = 8 * 140 + 3 + 11 * b
        covering = [
            (sum((start + digit) // 8 == c for digit in range(11)), c)
            for c in range(140, 152)
        ]
        w, c = max(covering)
        a = max(0, start - 8 * c)
        assert 6 <= w <= 8 and a + w <= 8
        top = int((start + 10) // 8 == c)
        assert all(start <= 8 * c + j <= start + 10 for j in range(a, a + w))
        for k in range(16):
            first = 16 * a
            good = [(8 * k - s) % 128 for s in range(first, first + 16 * w - 7)]
            assert len(set(good)) == len(good)
            for s in good:
                pivot = (8 * k - s) % 128
                for u in range(8):
                    assert (8 * k + u - s) % 128 == pivot + u
                    assert first <= pivot + u < first + 16 * w
            assert 48 * c // 1024 == (48 * c + k) // 1024
        print(
            "slice, chosen slot, first chunk, plane count, top included",
            b,
            c,
            a,
            w,
            top,
        )


def bounds(w, top):
    n = 16 * w - 7
    outside = 128 - n
    factor = (
        sum(
            comb(outside, d) * radical(comb(n, 31 - d))
            for d in range(min(31, outside) + 1)
        )
        / 2**98
    )

    def bias(j):
        a = LOWER ** (j - 1)
        b = TOP ** (j - 1)
        weight = (1 + a) ** (16 * (w - top)) * (1 + b) ** (16 * top)
        return min(F(1), factor * radical(DENSITY * weight))

    def mass(j):
        return min(F(1), comb(16, j) * rank_mass(8 * j))

    assert all(bias(j) >= bias(j + 1) for j in range(1, 16))
    eps = bias(16) + sum(mass(j) * (bias(j) - bias(j + 1)) for j in range(1, 16))
    last = factor * radical(2**w * DENSITY)

    def norm(k):
        return sum(
            x * (loss(v, i) + radical(last if v >= 2 else eps))
            for v, row in enumerate(absolute(k))
            for i, x in enumerate(row)
            if i and x
        )

    return (
        [ceil(x * 10**12) for x in (factor, eps, last)],
        ceil(norm(1) * 10**6),
        ceil(norm(2)),
    )


def certify():
    assert reference()[1] == 0 and reference()[2] == 157352
    for w in range(6, 9):
        for top in [0, 1]:
            vals, first, second = bounds(w, top)
            assert first <= 676000 and second <= 6591
            print(
                "planes, top, factor and two biases in 10^-12, first in 10^-6, second",
                w,
                top,
                *vals,
                first,
                second,
            )
    select = F(1000421, 10**6)
    bad = F(1, 2**199)
    for cost in [5000, 5500, 6000, 7000, 8192, 9632]:
        mass = 16 * select * (bad + (F(676, 1000) / (cost - 4816)) ** 2)
        print(
            "mean threshold, selected union for 16 cells in ppb",
            cost,
            ceil(mass * 10**9),
        )
        if cost == 6000:
            assert mass < F(5220, 10**9)


if __name__ == "__main__":
    indices()
    certify()
