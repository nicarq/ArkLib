from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial

from envelope import (
    CELLS,
    COMMON,
    FIELD,
    LEVELS,
    SCALE,
    WIDTH,
    Q,
    histogram,
    square,
    upper_cosine,
)


def angle():
    def series(n, terms):
        return sum(F((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(terms))

    assert 16 * series(5, 6) - 4 * series(239, 3) > F(314159, 100000)
    for i in range(CELLS // 2 + 1):
        x = F(314159 * i, 100000 * CELLS)
        assert F(upper_cosine(i), COMMON) == sum(
            (-1) ** k * x ** (2 * k) / factorial(2 * k) for k in range(5)
        )
    print("rational angle and", CELLS // 2 + 1, "cosine grid values checked")


def convolution():
    counts, caps = histogram()
    width = 33
    assert Q**8 < 256**width
    packed = int.from_bytes(
        b"".join(n.to_bytes(width, "little") for n in counts), "little"
    )
    power = (packed**8).to_bytes(width * (8 * LEVELS + 1), "little")
    exact = [
        int.from_bytes(power[i : i + width], "little")
        for i in range(0, len(power), width)
    ]
    assert exact[:LEVELS] + [sum(exact[LEVELS:])] == square(square(square(counts)))
    assert all(x * 64**i >= SCALE * 63**i for i, x in enumerate(caps))
    print("untruncated polynomial coefficients", len(exact), "mass", sum(exact))


def matched():
    root = 983270775
    assert root**2 % FIELD == FIELD - 1
    for k in range(1, WIDTH):
        r = root * k % FIELD
        assert min(r, FIELD - r) >= WIDTH
    print("all", WIDTH - 1, "nonzero positive filter offsets")


def reuse():
    n = 1024

    def label(i):
        block, j = divmod(i % n, 128)
        return 64 * block + j % 64

    for shift in range(n):
        uses = Counter(label(i + shift) for i in range(n))
        assert len(uses) == n // 2 and set(uses.values()) == {2}
    print(n, "rotations each touch", n // 2, "matched pairs exactly twice")


def cyclic():
    trials = 0
    for n in (3, 4, 5):
        for choices in product(range(3), repeat=n):
            table = [[[2, 1], [2, 0]], [[1, 0], [0, 2]], [[1, 3], [2, 2]]]
            total = 0
            for bits in product((0, 1), repeat=n):
                value = 1
                for j, choice in enumerate(choices):
                    value *= table[choice][bits[j - 1]][bits[j]]
                total += value
            budget = 1
            for choice in choices:
                budget *= sum(x * x for row in table[choice] for x in row)
            assert total * total <= budget
            trials += 1
    print("cyclic two-use comparisons", trials)
    assert F(1003291, 10**6) * 10 * 2**94 * (F(1, 2**197) + F(8, 2**1568)) < F(1, 2**99)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    angle()
    convolution()
    matched()
    reuse()
    cyclic()
