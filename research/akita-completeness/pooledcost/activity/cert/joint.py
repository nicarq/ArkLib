from fractions import Fraction as F
from math import ceil
from pathlib import Path

from aggregate import ROW
from common_report import PPB
from observations import g


def cost(v):
    return ceil(1 + F(200, 199) * (F(PPB, 65536) + v))


def tradeoff(key, m, x):
    print("image hypothesis", key, cost(x + 1526961))
    for a in (500, 550, 600, 625, 650, 675, 683, 700, 725, 749, 750, 765, 780):
        total = cost(g(F(a, 1000)) * m)
        if total <= 4000000:
            print("tail", key, a, total, 4000000 - total)


if __name__ == "__main__":
    for line in Path("summary.log").read_text().splitlines():
        key, m, x, *_ = ROW.fullmatch(line).groups()
        tradeoff(key, int(m), int(x))
