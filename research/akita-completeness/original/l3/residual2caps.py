from fractions import Fraction as Q
from pathlib import Path

from residual import RES, exp_price, plans, premium, price_using

assert __debug__
T = [
    int(s.split()[1])
    for s in Path(__file__).with_name("two.txt").read_text().splitlines()
]


def two(L, a):
    w = [exp_price(x, a) for x in T]

    def ok(r):
        return (
            512 * price_using(2, 9632 + r, w) + 141 * L * RES
        ) * 40 <= 39 * a * 512 * RES

    l = 0
    u = 55000
    while l + 50 < u:
        z = 50 * ((l + u) // 100)
        if ok(z):
            l = z
        else:
            u = z
    assert ok(l) and not ok(l + 50)
    assert all(premium(n, l, a, L) <= Q(39, 40) for n in [0, 1])
    return l


if __name__ == "__main__":
    for L, (a, B) in plans.items():
        r = two(L, a)
        print(L, a, r, r - B[2])
