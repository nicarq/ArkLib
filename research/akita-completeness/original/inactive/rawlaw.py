import sys
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, prod
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "universal"))
from dyadic import cell
from fromsource import root

assert __debug__
rho = F(2**32, 2**32 - 99)
r = F(7, 8)
orders = tuple(range(4, 17, 2))
h = F(641, 1000)
w = F(3, 10)
density = 1 + 2 * h**6 + 13 * w**6
square = 1 + 2 * h**12 + 13 * w**12


def check():
    lo = F(19508, 100000)
    hi = F(196, 1000)
    assert ((2 - 4 * lo**2) ** 2 - 2) ** 2 > 2 > ((2 - 4 * hi**2) ** 2 - 2) ** 2 > 0
    assert lo * 8 * h > 1 and 3 * lo - 4 * hi**3 > F(1, 2)
    assert 1 - hi**2 > F(980, 1000) ** 2
    assert 1 - lo**2 < F(981, 1000) ** 2
    assert (4 * F(924, 1000) ** 2 - 2) ** 2 > 2
    assert F(708, 1000) ** 2 > F(1, 2)
    c = F(924, 1000) * F(981, 1000)
    e = F(924, 1000) * F(708, 1000)
    assert w >= F(1, 4) and e >= F(1, 2)
    assert c * (1 + hi / 2) < 1 and e * F(3, 2) < 1
    assert w >= e / 4 + F(1, 8)
    assert density**128 * rho**2048 < 2**26
    assert square**128 < F(342, 100)


@cache
def rising(k, u):
    return prod(i + u for i in range(k))


@cache
def gammas(k, copies):
    row = [rising(i, r * copies) * rising(i, r) / factorial(i) for i in range(k + 1)]
    for _ in range(6):
        row = [sum(row[i] * row[n - i] for i in range(n + 1)) for n in range(k + 1)]
    return root(row[-1] * factorial(k), k)


def grid(k, b=16, copies=1):
    variance = F(b * b - 1, 12)
    centered = 1024 * variance * gammas(k, copies)
    mean = 4 * 3584 * root(rising(k, r * copies), k)
    return (centered + mean) / copies


@cache
def low(k, loss):
    moments = tuple(cell(i, 1)[k] for i in (16, 8, 4, 2, 1))
    z = F(moments[-1])
    for i, cost in enumerate((129, 98, 29, 0)):
        z += (moments[i] - moments[i + 1]) * min(1, root(loss / 2**cost, 2))
    return root(z, k) / 2


def sign(k):
    return root(
        F(sum(comb(31, i) * (31 - 2 * i) ** (2 * k) for i in range(32)), 2**31), k
    )


@cache
def raw(k):
    z = grid(2 * k, copies=2) * root(square**128, 2 * k)
    m = (root(grid(k, 8) * sign(k), 2) + root(z, 2)) ** 2 / 256
    return tuple(x * root(rho**2048, k) for x in (grid(k), z, m))


def ceil(x):
    return -(-x // 1)


def replay():
    check()
    for k in orders:
        u = ceil(low(k, rho**128))
        v = ceil(low(k, F(2**26)))
        assert u <= 1105 and v <= 1470
        print(k, *(ceil(x) for x in raw(k)), u, v)


if __name__ == "__main__":
    replay()
