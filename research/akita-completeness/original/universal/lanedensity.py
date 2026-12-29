import sys
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import CYL, MASS

assert __debug__
D = 2**96


def root(a, b, moment):
    n = ceil(1.0000000001 * 2 ** ((log2(a) - log2(b)) / moment) * D)
    while pow(n, moment) * b < a * D**moment:
        n *= 2
    return n


@cache
def binary(n, j, moment):
    def k(a):
        return sum(
            (-1) ** b * comb(a, b) * comb(n - a, j - b) for b in range(min(a, j) + 1)
        )

    return sum(comb(n, a) * k(a) ** moment for a in range(n + 1))


@cache
def quart(n, j, moment):
    return sum(comb(n, k) * 2**k * binary(n - k, j, moment) for k in range(n - j + 1))


@cache
def partial(n, j, k, i, moment):
    return root(
        binary(k, i, moment) * quart(n - k, j - i, moment),
        2 ** (moment * i // 2),
        moment,
    )


@cache
def octal(n, j, moment):
    return sum(
        comb(n, k)
        * 2**k
        * sum(
            partial(n, j, k, i, moment) for i in range(max(0, j - n + k), min(k, j) + 1)
        )
        ** moment
        for k in range(n + 1)
    )


def charge(d, moment=12):
    assert moment > 0 and moment % 2 == 0
    fun = [0, binary, quart, octal][d]
    denom = D * MASS
    x = sum(
        root(
            2 ** ((128 - n) * d) * fun(n, j, moment), D**moment if d == 3 else 1, moment
        )
        for n, j, _, m in CYL
    )
    return F(x, denom) ** moment


if __name__ == "__main__":
    assert all(comb(n, j) == m for n, j, _, m in CYL)
    for d in range(1, 4):
        a = charge(d)
        print(d, log2(a), flush=True)
        assert a < 2 ** [0, 4, 17, 119][d]
