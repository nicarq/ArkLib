from fractions import Fraction as F
from math import comb, ceil
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parents[1]))
from slot_bound import DENSITY, LOWER, TOP, bias, collision

LANES = 64
UNIT = 2**32 - 2**8


def placement():
    for w in range(1024):
        pos = [1024 * b + w for b in range(12) if (1024 * b + w) // 16 % 3 == 0]
        c = [s // 48 for s in pos]
        assert len(c) == 4 and c == [c[0] + 64 * i for i in range(4)]
        labels = [(r * 256 + j - 16768) // 11 for r in range(66, 109) for j in c]
        assert min(labels) >= 0 and max(labels) < 1024 and len(set(labels)) == 172
    print("1024 channels, 43 rows, four distinct labels each")


def square(t):
    a = F(3**7, 2**129)
    return a * (1 + 3 * LOWER**t) ** 112 * (1 + 3 * TOP**t) ** 16


def product(x):
    return F(ceil(2**192 * DENSITY**4 * x), 2**192) ** 20


def main():
    assert __debug__
    placement()
    few = parity = dense = F()
    count = 0
    for t in range(LANES + 1):
        core = comb(LANES, t) * UNIT**t
        count += core * 2 ** (8 * (LANES - t))
        if t >= 9:
            dense += core * 2 ** (8 * (LANES - t)) * product(square(t))
        else:
            if t:
                few += core * product(bias(1) ** 2)
            parity += core * (2 ** (8 * (LANES - t)) - 1) * product(collision(121))
    assert count == 2**2048 and few + parity + dense < F(1, 2**306)
    print(
        "square budgets times 2^320", *(ceil(x * 2**320) for x in (few, parity, dense))
    )
    print("four-cell comparison exponent", 153)


if __name__ == "__main__":
    main()
