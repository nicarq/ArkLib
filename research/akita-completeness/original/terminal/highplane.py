from collections import Counter
from fractions import Fraction as F
from math import factorial

from coherent import P, mu
from outerplane import grade

assert __debug__
fields = {12, 13, *range(16, 23)}
extra = {
    (i // 64 + 6, i % 64 * 8)
    for r in fields
    for b in range(4, 10)
    for i in [30 + 10 * r + b]
}


def layout():
    from outerplane import fresh

    assert len(extra) == 54 and not (extra & fresh)
    sizes = Counter(j for r, j in extra | fresh)
    assert Counter(sizes[j] - int(j not in [208, 216]) for j in range(0, 512, 8)) == {
        1: 10,
        2: 54,
    }
    assert sum(r == 9 and j not in [208, 216] for r, j in extra) == 36


def polynomial(rate, n, h, bits):
    from tilt9 import above, upperword

    B = 224 * 8 * F(1029, 2)
    A = 224 * 8 * 1540 - B
    W = 224 * 8 * 16206
    assert n % 2 == 0 and A > B
    assert (
        sum((rate * W) ** i / factorial(i) for i in range(n))
        + above(rate * A) * F(W, A) ** n
        < 2**bits
    )

    def transform(x):
        return (
            above(-B * x / 128) ** 128 * upperword(x) ** 256 * upperword(2 * x) ** 768
        )

    error = above(rate * A - n) * (F(n) / (h * A)) ** n * (transform(h) + transform(-h))
    assert error * 2**40 < 1


def inflation(t):
    w = 2 * t * F(85, 4) * 3844 / 10**6
    return (
        t
        * 12152
        * F(85, 4)
        * (80 * w / (1 - w) + 832 * w / (1 - 2 * w) + 128 * w / (1 - 4 * w))
        / (2 * 10**6)
    )


def proof():
    layout()
    q = 2**32 - 99
    tau = P.theta / 10**6
    radius = F(1, 4)
    gap = radius - 2 * tau * 124 * 5952 * (1 + mu * F("1.48"))
    assert gap > 0
    assert 2 * 1024 * P.upper(-(gap**2) / (4 * tau * 248)) < F(1, 10**12)
    collision = (
        sum(P.upper(2 * radius * i) for i in range(16))
        / sum(1 / P.upper(-radius * i) for i in range(16)) ** 2
    )
    assert collision < F(".36") ** 2
    assert 36 * 2 ** (455 + 64 + 180) * F(".36") ** (8 * 64) < 1
    assert q**64 > 36 * 2 ** (1153 + 128 + 180)
    v = F(224, 10**6)
    polynomial(F(".00009"), 54, F(".00065"), 455)
    polynomial(v, 140, F(".00105"), 1153)
    assert 1024 * F(99, 2**32) * P.upper(v * 2 * 1540) + F(1, 2**40) + F(1, 2**128) < F(
        ".00005"
    )
    x = 2 * tau * F(217, 4) / F(".06")
    loss = x * 54 * 224 * 512 * F(99, q)
    bound = 1 + x * 54 * 224 * 512
    assert loss + bound * F(1, 2**26) < F(".00005")
    assert all(
        inflation(grade(i, h)[0]) < F(".24")
        for h in [0, 1]
        for i in range(1, 9 if h else 11)
    )

    assert (1 + F(1, 2**64) + F(1, 2**40)) ** 3 / (
        (1 - F(1, 10**12)) * (1 - F(".00005")) ** 2
    ) < 1 + F(".001")
    for a, b, digits in [("91.17", "91.16", 130), ("76.96", "76.95", 108)]:
        assert (
            P.upper(F(b)) * (P.upper(F(".001") - F(a)) + F(1, 2**147) + F(1, 2**179))
            < 1
        )
        assert P.upper(-F(b)) * 2**digits < 1


if __name__ == "__main__":
    proof()
