from fractions import Fraction
from itertools import accumulate
from math import comb, factorial
from pathlib import Path


def _prices():
    folder = Path(__file__).resolve().parents[2] / "l3"

    def read(n):
        return dict(tuple(map(int, line.split()))
                    for line in (folder / f"direct{n}.txt").read_text().splitlines())

    tables = {11: read(11), 12: read(12)}

    def price(n, entries, extra=0):
        return tables[n][50 * ((196 * entries + extra + 49) // 50)]

    r = [price(11, 249)] + [price(12, 249, d) for d in (0, 5000, 5500)]
    b = [price(11, 227), price(12, 227, 4000)]
    tiles = [(10, 0), (12, 8500), (8, 17000), (12, 12000), (20, 3500), (2, 12000)]
    b.append(Fraction(sum(count * price(12, 227, d) for count, d in tiles), 64))
    assert r == [329705905, 333371902, 880530108, 962069239]
    assert b == [126574931, 309670145, Fraction(918274846875, 1000)]
    print("R and B in billionths", *r, *b)


def _legal_shifts():
    remaining = 2**98
    n, fixed = 128, 0
    pieces = []
    for k in range(31, 0, -1):
        while comb(n, k) > remaining:
            n -= 1
        pieces.append((fixed, (1 << n) - 1))
        fixed |= 1 << n
        remaining -= comb(n, k)
        if not remaining:
            break
    assert remaining == 0

    def rotate(bits, d):
        return ((bits << d) | (bits >> (128 - d))) % 2**128

    def overlap(d):
        count = 0
        for fixed, free in pieces:
            a, b = rotate(fixed, d), rotate(free, d)
            for c, e in pieces:
                required = a | c
                left = 31 - required.bit_count()
                if left >= 0 and not (required & ~(a | b) or required & ~(c | e)):
                    count += comb((b & e).bit_count(), left)
        return Fraction(count, 2**98)

    assert overlap(0) == 1
    mean = 2 * sum(overlap(d)**6 for d in range(128))
    assert Fraction(20943, 1000) < mean < Fraction(20944, 1000)
    print("mean legal shifts per half below 20.944")


def _moment():
    counts = [[comb(n, k) for k in range(n + 1)] for n in range(342)]
    sums = [list(accumulate(row, initial=0)) for row in counts]

    def tail(n, t):
        return sums[n][max(0, min(n + 1, (n - t) // 2 + 1))]

    for n in range(97, 342):
        single = tail(n, 36) + tail(n, 38)
        moment = mean = 0
        for d, weight in enumerate(counts[n]):
            a = n - d
            joint = 0
            for k in range(d // 2 + 1):
                v = d - 2 * k
                hits = tail(a, 36 + v) + tail(a, 38 + v)
                if v >= 37:
                    hits += tail(a, 36 - v) + tail(a, 38 - v) - 2**a
                joint += (2 if v else 1) * counts[d][k] * hits
            moment += weight * joint**9
            mean += weight * joint
        assert mean == single**2
        line = Fraction(16 * (n - 96), 10**6)
        p = Fraction(single, 2**n)
        upper = (p**2 / line - p) / 128
        assert upper > 0 and upper**9 >= Fraction(moment, 2**(10 * n))
    saving = Fraction(16 * (476 * 31 - 128 * 96), 10**6)
    e = Fraction(2718, 1000)
    assert e < sum(Fraction(1, factorial(i)) for i in range(7))
    assert 3312**2 > 24 * 2 * Fraction(2625, 10000) * 2 * 30 * 14336
    assert 4 / (e**24 * Fraction(995, 1000)) < Fraction(2, 10**10)
    passed = (9 / (512 * e * saving))**9
    assert passed < Fraction(85, 10**9)
    bound = Fraction(15, 10**8)
    assert passed * (1 + Fraction(21, 100) + Fraction(441, 1000)) < bound
    assert 1 - 4096 * bound > Fraction(99938, 10**5)
    print("sum lower bound", saving, "mean admission below 85 billionths")


if __name__ == "__main__":
    _prices()
    _legal_shifts()
    _moment()
