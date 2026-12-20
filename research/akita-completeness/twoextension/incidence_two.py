from fractions import Fraction as F
from itertools import product
from math import ceil, comb

ATOM = F(54, 1000)
MAX_WEIGHT = F(1, 112)
AXIS_WEIGHT = F(1, 28)


def projective_count(k):
    return (19 ** max(0, k) - 1) // 18


def mixed(i, j):
    return projective_count(min(i, j)) * max(i, j) * AXIS_WEIGHT


def counts(r):
    whole = F(10**r - 1, 9)
    pure = (F(11, 2) ** r - 1) / 9
    extra = F(
        2
        * sum(
            comb(r, k) * 3 ** (r - k) * projective_count(k - 2) for k in range(r + 1)
        ),
        4**r,
    )
    opposite = F(2, 4**r) * sum(
        comb(r, s) * 2 ** (r - s) * comb(s, k) * mixed(k, s - k)
        for s in range(r + 1)
        for k in range(s + 1)
    )
    return whole, pure + extra, opposite


def enumerate_counts(r):
    total = [F(), F(), F()]
    for pattern in product(range(4), repeat=r):
        a, b, c, d = (pattern.count(i) for i in range(4))
        total[0] += projective_count(a + b) + projective_count(c + d)
        total[1] += (
            projective_count(a)
            + projective_count(b)
            + projective_count(c - 2)
            + projective_count(d - 2)
        )
        total[2] += mixed(a, b) + mixed(c, d)
    return tuple(x / 4**r for x in total)


def deficiency(r, case):
    whole, pure, opposite = counts(r)
    base = whole * ATOM**4
    if case == "large":
        return base + (pure + 40 * opposite) * (ATOM**3 - ATOM**4)
    if case == "quadratic":
        return base + 4 * opposite * (ATOM**2 - ATOM**4)
    if case == "universal":
        return max(deficiency(r, "large"), deficiency(r, "quadratic"))
    if case in (4, 6, 8):
        return whole * ATOM**case
    raise ValueError(case)


def incidence(case):
    b, c, d = (deficiency(r, case) for r in (2, 3, 4))
    return b, c, d, (1 + 3 * MAX_WEIGHT) * b, (1 + 6 * MAX_WEIGHT) * c, MAX_WEIGHT * c


def errors(case):
    b, c, d, f, g, e = incidence(case)
    return (
        0,
        0,
        381 * b + F(1, 1000),
        5220 * c + 8780 * f + F(1, 50),
        72000 * d + 73000 * g + 188000 * (b + e) + 1,
    )


def report():
    for r in (2, 3, 4):
        assert counts(r) == enumerate_counts(r)
        assert deficiency(r, "large") > deficiency(r, "quadratic")
        print("r", r, "normal counts", *(str(x) for x in counts(r)))
    assert F(2, 224) == MAX_WEIGHT
    assert F(2, 56) == AXIS_WEIGHT
    for case in ("universal", "quadratic", 4, 6, 8):
        print(
            "case",
            case,
            "incidences in billionths",
            *(ceil(10**9 * x) for x in incidence(case)),
        )
        print(
            "case",
            case,
            "costs in millionths",
            *(ceil(10**6 * x) for x in errors(case)),
        )


if __name__ == "__main__":
    report()
