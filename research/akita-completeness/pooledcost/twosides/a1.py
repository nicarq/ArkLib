from itertools import product
from math import comb, floor, gcd
from fractions import Fraction as F
from gains import Q, layers, S
from extension import orbit


def bad_digit(n):
    d0 = max(F((4 * 16**d - 2) * 16 ** (7 - d), Q) for d in range(8))
    assert d0 <= F(250001, 10**6)
    p = sum(
        comb(n, j) * (2 * d0) ** j * (1 - 2 * d0) ** (n - j)
        for j in range(n - 6, n + 1)
    )
    return min(F(1), p)


def ternary(w):
    x = []
    for u in product(range(-2, 3), repeat=w):
        if all(i == 0 for i in u) or gcd(*u) > 1:
            continue
        if next(i for i in u if i) < 0:
            continue
        x.append(u)
    assert 2 * len(x) == 5**w - 3**w
    return len(x)


def check(w, n):
    L = 128 - n
    assert 16 * (w - 1) <= L
    A = ternary(w)
    bad = F(A * (A + 1) // 2, 2 ** (41 - (128 + 16 * (w - 1) + 15) // 16))
    assert 2 * 41 * 2 * 64 < 37449
    short = F(1, 2 ** (41 - 16))
    delta = bad_digit(n)
    aux = min(
        sum(2048 - a <= 16 * j <= 2048 - a + L for j in range(117))
        for a in range(256, 1792)
    )
    prob = single = other = empty = 0
    for size, k, mass in layers():
        if size < 117:
            continue
        for t in range(1, min(w, k) + 1):
            count = comb(w, t) * comb(size - w, k - t)
            m = 2**t * comb(w, t)
            prob += count * (1 - orbit(m, (m - 1) * delta))
        count = comb(size - w, k) - comb(size - w - aux, k)
        single += count
        empty += comb(size - w, k)
        other += comb(size, k) - comb(size - aux, k)
    prob += min(single, F(empty * other, S)) * (1 - delta) / 2
    out = 2149 * prob / S
    print(
        w,
        n,
        aux,
        A,
        float(delta),
        float(short),
        float(bad),
        float(out),
        float(out * (1 - short - bad)),
    )
    return floor(out), bad + short


if __name__ == "__main__":
    g, e = check(5, 64)
    assert g >= 1662 and e < F(1936, 10**6)
