from fractions import Fraction as F
from math import ceil
from os import environ
from sys import path

path.insert(0, environ["SRC"])
from fourword.residual import certificate as c

c.CAPS = (5500, 5750, 6000, 6250, 6500, 6750, 7000, 7500, 8500, 14336)
SCALE = 1500
SHIFT = 620


def main(scale=SCALE, shift=SHIFT):
    assert __debug__
    guide, rates, _ = c.prices(environ["TARIFF"])
    losses = [
        1480 * F(max(0, 50 * j - 49 - 19264 - shift), scale) ** 4 for j in range(1722)
    ]
    for cap, profile in c.ratios(1, guide, rates):
        fees = []
        for column in c.table(1, profile):
            gap = max(10**6 * q - p for p, q in zip(losses, column, strict=True))
            assert gap >= 0
            fees.append(ceil(gap))
        assert len(fees) == 8
        print(cap, scale, *fees, flush=True)


if __name__ == "__main__":
    main()
