from math import comb, log2

import combine
from law import F, Q, p, rr

assert __debug__
alpha = F("0.7115")
shell = comb(128, 31) * 2**31
density = 4096 * rr ** (96 * 128)
budget = density / alpha**3


def delta(count, step):
    return F(Q - 1, p - 1) * 9 ** (4 * (step - 1)) / shell**count


def root(a, d):
    lo = 0
    hi = 2**512
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if F(mid, 2**512) ** d < a:
            lo = mid
        else:
            hi = mid
    return F(hi, 2**512)


def constant():
    fail = delta(3, 7) + F(p**3 - 1, p - 1) * 9**34 / shell**3
    count = 2**8192 * F(5, 4) ** 384 * F(1, 2 ** (288 * (4 * 7 + 3 * 3)))
    assert budget * (fail + root(count, 10)) < F(1, 2**200)
    assert density / 32 ** (4 * 51) < F(1, 2**200)


def span():
    draw = 15
    price = delta(3, draw)
    free = 22
    price += root(
        2**8192 * F(5, 4) ** 384 * F(1, 2 ** ((1152 - 20 * free) * draw)), draw
    )
    assert budget * price < F(1, 2**100)
    assert 2 * density / 32 ** (4 * (52 - 23)) < F(1, 2**100)


def layout():
    assert combine.design(5) >= 52
    row2 = [256 * i + 128 for i in [4, 5, 6]]
    cases = set()
    impaired = []
    for j in range(64):
        rows = []
        for begin in row2:
            k = begin + j
            assert 1108 <= k < 1780
            if (k - 1108) % 7 == 6:
                if k - 64 < 1108:
                    impaired.append(j)
                    rows.append(2)
                else:
                    assert (k - 64 - 1108) % 7 != 6
                    rows.append(1)
            else:
                rows.append(2)
        cases.add(tuple(rows))
        if j in impaired:
            assert rows == [2, 2, 2]
    assert len(cases) == 4 and impaired == [4, 11, 18]
    for begin in row2:
        assert sum((begin + j - 1108) % 7 == 6 for j in range(64)) <= 10
    assert 1792 + 116 == 1908 and 1908 + 64 == 1792 + 128 + 52


def split():
    layout()
    d = 17
    designs = F()
    for k in [1, 2, 3]:
        u = 2**k
        v = 64 // u
        size = (u - 1) * (v - 2)
        assert size >= 30
        designs += F(comb(6, k) * u, 2 ** (20 * size))
    assert designs < F(13, 2**600)
    clean = density * designs * 2 ** (12 * 20)
    full = 13 * delta(3, d)
    dual = 13 * (4 * delta(3, d) + delta(2, 7))
    choices = []
    for a in range(6):
        for bit in (0, 1):
            pts = [j for j in range(64) if (j >> a) % 2 == bit]
            tops = max(
                sum((i + j - 1108) % 7 == 6 for j in pts) for i in (1152, 1408, 1664)
            )
            imp = len(set(pts) & {4, 11, 18})
            choices.append((F(1, 2 ** (20 * (31 - bit))), tops, imp))
    choices.append((F(220, 2 ** (20 * 42)), 10, 3))
    for chance, tops, imp in choices:
        full += root(
            2 ** (52 * 128) * F(5, 4) ** 384 * (chance * 2 ** (12 * tops)) ** d, d
        )
        dual += root(
            2**8192 * F(5, 4) ** 768 * 2 ** (imp * 3 * 4 * (d - 7)) * chance**d, d
        )
    print("split exponents", -log2(clean), -log2(budget * full), -log2(budget * dual))
    assert max(clean, budget * full, budget * dual) < F(1, 2**68)


def spectral():
    constant()
    split()
    span()
    e = 44 * comb(24, 11)
    assert e < 2**27
    badprojection = density * 2 * comb(24, 11) * F(1, 32 ** (4 * (52 - 44)))
    assert badprojection < F(1, 2**120)
    assert Q > 2**127
    basic = F(2, Q * (2**32 - 99) ** 2) + F(10**6 + 5 * e, Q**2)
    cost = basic + F(6, Q * 2**68) + F(1, 2**200) + (badprojection + F(1, 2**100)) / Q
    print("fixed error exponent before the ratio count", -log2(cost))
    assert cost < F(1, 2**190)


if __name__ == "__main__":
    spectral()
