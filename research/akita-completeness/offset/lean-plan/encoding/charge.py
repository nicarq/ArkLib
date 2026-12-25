"""Recomputes the encoding charge of budget.encoding_bound(True) in the form Encoding.lean uses."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, comb, lcm

ALPHA = F(12, 25)
LAM = F(31, 128)
SHELL = comb(128, 31) * 2**31
LCM = lcm(*range(1, 62))


def one_row():
    one = Counter()
    for i in range(32):
        for j in range(32 - i):
            k = 31 - i - j
            ch = comb(48, i) * comb(32, j) * comb(48, k) * 2**k
            for a in range(i + 1):
                for b in range(j + 1):
                    one[2 * (2 * a - i) + 2 * b - j] += ch * comb(i, a) * comb(j, b)
    assert sum(one.values()) == SHELL
    return one


def seven_rows():
    one = one_row()
    seven = Counter({0: 1})
    for _ in range(7):
        nxt = Counter()
        for x, m in seven.items():
            for y, n in one.items():
                nxt[x + y] += m * n
        seven = nxt
    return seven


def extra_n(a):
    if a == 0:
        return 128 * LCM
    return 217 * LCM // a if a < 62 else 0


def hinge_n(v, pivot):
    return (v - pivot) * 32 * LCM + extra_n(v - pivot) if pivot <= v else extra_n(pivot - v)


def ftot(g):
    return 49 * sum(hinge_n(16 * g, 28672 + h) for h in range(1937, 2001)) + 48 * sum(
        hinge_n(16 * g, 28672 + h) for h in range(2000, 2064)
    )


def main():
    seven = seven_rows()
    fsum = sum(n * ftot(z + 1792) for z, n in seven.items())
    hcap = F(128) / ALPHA**7 * F(fsum, 64 * 48 * 49 * 32 * LCM * SHELL**7)
    r = F(5119, 5000)

    def cosh(k):
        return (r**k + r ** (-k)) / 2

    m = (cosh(32) - 1) / (32**2 * 7 * 128)
    rsum = sum(r ** (-(2016 - u)) + r ** (-(2081 + u)) for u in range(-32, 32)) / 64
    c = F(128) / ALPHA**7 * rsum * (1 + 224 * LAM * (cosh(62) - 1) / 62**2)
    cut = 361267
    assert c * (1 + m * cut) ** 217 <= hcap
    e4 = F(49117995, 2)
    eps = min(256 * hcap, 256 * c + (hcap - c) * e4 / cut)
    print("lcm(1..61) =", LCM)
    print("shell =", SHELL)
    print("fsum =", fsum)
    print("fsum bits =", fsum.bit_length())
    print("256*hcap =", float(256 * hcap))
    print("c =", float(c), "m =", float(m), "hcap =", float(hcap))
    print("c(1+m cut)^217 / hcap =", float(c * (1 + m * cut) ** 217 / hcap))
    print("eps(E*_4) =", float(eps), "ceil 1e12:", ceil(eps * 10**12))
    for digits in (30, 40):
        s = 10**digits
        hu, cu, mu = F(ceil(hcap * s), s), F(ceil(c * s), s), F(ceil(m * s), s)
        ok = cu * (1 + mu * cut) ** 217 <= hu
        e = min(256 * hu, 256 * cu + (hu - cu) * e4 / cut)
        print(digits, ok, ceil(hcap * s), ceil(c * s), ceil(m * s), float(e), e <= F(157056, 10**9))


if __name__ == "__main__":
    main()


def nat_checks():
    """The natural-number inequalities that Encoding.lean proves by kernel evaluation."""
    a, b = 5119, 5000
    for big in (32, 62):
        assert all(
            big**2 * (a**v - b**v) ** 2 * (a**big * b**big) <= v**2 * (a**big - b**big) ** 2 * (a**v * b**v)
            for v in range(big + 1)
        )
    rn = sum(b ** (2048 - v) * a ** (64 + v) + b ** (2049 + v) * a ** (63 - v) for v in range(64))
    k = 8 * 3844 * (a**62 * b**62)
    assert 128 * 25**7 * rn * (k + 217 * (a**62 - b**62) ** 2) * 10**30 <= 74939069741553 * (12**7 * 64 * a**2112 * k)
    assert (a**32 - b**32) ** 2 * 10**30 <= 323584740045928169205139 * (2 * (a**32 * b**32) * (1024 * 7 * 128))
    assert 74939069741553 * (10**30 + 323584740045928169205139 * 361267) ** 217 <= 2310314239391115540403908 * (10**30) ** 217
    assert 3**128 < 2**203 and (3**128) ** 7 < 2**1421
    print("natural-number checks pass")


if __name__ == "__main__":
    nat_checks()
