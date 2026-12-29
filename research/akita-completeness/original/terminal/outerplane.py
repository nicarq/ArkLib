from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil

import coherent as C
from coherent import P

assert __debug__
fresh = {
    (i // 64 + 6, i % 64 * 8)
    for r in (*range(12), 14, 15, *range(23, 30))
    for b in range(4, 10)
    for i in [30 + 10 * r + b]
}


def layout():
    assert len(fresh) == 126
    count = Counter(j for r, j in fresh)
    assert all(6 <= r <= 11 and r != 9 and not 208 <= j < 224 for r, j in fresh)
    for j in range(0, 512, 8):
        if not 208 <= j < 224:
            assert count[j] > 0
            count[j] -= 1
    assert Counter(count[j] for j in range(0, 512, 8)) == {0: 14, 1: 36, 2: 14}
    assert sum(count.values()) == 64
    assert 217 * (4816 - 56) == 12152 * 85
    assert sum(v * v for v in [1, 2, 4, 8]) == 85


def inflation(t):
    w = 2 * t * F(85, 4) * 3844 / 10**6
    assert w > 0 and 2 * w < 1
    return (
        t
        * 12152
        * F(85, 4)
        * (288 * w / (1 - w) + 224 * 2 * w / (1 - 2 * w))
        / (2 * 10**6)
    )


@cache
def grade(i, high):
    step = 60 if high else P.steps[i]
    d = min(7, i if i < 9 else i - 3)
    t = F(ceil(C.raw(step, P.m.maxj[d], 1)[0] * 10**13), 10**7)
    n = 0 if i == 8 else 1 + (i >= 9)
    g = F(55 if high else P.gamma[i], 100) if n else F(0)
    return t, g, n


def proxy(u, v):
    h = 14 * P.theta * F(217, 4000000) / u
    assert P.upper(128 * h) * F(85, 4) < v
    for w in [1, 2]:
        for a in [-1, 1]:
            assert (
                sum(
                    (a * d - F(".6"))
                    * (
                        P.upper(h * w * d * d)
                        if a * d > 0
                        else 1 / P.upper(-h * w * d * d)
                    )
                    for d in range(-8, 8)
                )
                < 0
            )
        assert F(".6") ** 2 / (2 * v) < h * w * F(43, 2)


def verify():
    C.proof()
    layout()
    proxy(F(".12"), 23)
    proxy(F(".06"), 25)
    assert P.upper(F("-.45")) + P.upper(F("-1.05")) < 1
    assert F("13.40") - F("7.03") == F("6.37")
    for high in [False, True]:
        for i in range(1, 9 if high else 11):
            assert inflation(grade(i, high)[0]) < F(".132")
    assert P.upper(F("91.17")) * (P.upper(F("-91.18")) + F(1, 2**140)) < 1
    assert P.upper(F("76.96")) * (P.upper(F("-76.97")) + F(1, 2**140)) < 1
    assert P.upper(F("-91.17")) * 2**130 < 1 and P.upper(F("-76.96")) * 2**108 < 1


if __name__ == "__main__":
    verify()
