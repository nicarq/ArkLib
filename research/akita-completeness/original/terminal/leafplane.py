import sys
from collections import Counter
from fractions import Fraction as F

from coherent import P
from outerplane import grade

assert __debug__
images = {(i // 64 + 6, 8 * (i % 64)) for i in range(30, 330)}
D = 3234


def norm():
    from certificate import sin_range

    d = sin_range(8)[0]
    assert d > 0
    sizes = [sin_range(8 * k)[1] for k in range(32)]
    for i in range(32):
        for j in range(32 - i):
            for h in range(32 - i - j):
                a = [sizes[k] for k in [i, j, h, 31 - i - j - h]]
                assert 3 * sum(a) ** 2 + 2 * sum(x * x for x in a) <= D * d * d


def inflation(t):
    w = 2 * t * F(85, 4) * D / 10**6
    assert 0 < 8 * w < 1
    return (
        t
        * 12152
        * F(85, 4)
        * sum(
            m * n * n * w * p / (1 - n * w * p)
            for m, n, p in [(144, 3, 1), (352, 4, 1), (16, 4, 2)]
        )
        / (2 * 10**6)
    )


def prove():
    norm()
    counts = Counter(j for r, j in images)
    assert len(images) == 300 and all(counts[j] == 4 for j in [208, 216])
    assert Counter(counts[j] - int(j not in [208, 216]) for j in range(0, 512, 8)) == {
        3: 18,
        4: 46,
    }
    assert inflation(P.theta) < F("1.3")
    assert 54 + 120 == 174
    q = 2**32 - 99
    x = 2 * P.theta * F(217, 4000000) / F(".06")
    assert x * 174 * 224 * 512 * F(99, q) + (1 + x * 174 * 224 * 512) * F(1, 2**26) < F(
        ".00015"
    )
    assert (1 + F(1, 2**40) + F(1, 2**64)) ** 3 / (
        (1 - F(1, 10**12)) * (1 - F(".00005")) * (1 - F(".00015")) * (1 - F(1, 2**26))
    ) < 1 + F(".001")
    for a, b, digits in [("91.17", "91.16", 130), ("76.96", "76.95", 108)]:
        assert (
            P.upper(F(b)) * (P.upper(F(".001") - F(a)) + F(1, 2**147) + F(1, 2**152))
            < 1
        )
        assert P.upper(-F(b)) * 2**digits < 1
    assert 2 * P.upper(F("-.70")) < 1
    for v, d in [(F("90.46"), 130), (F("76.25"), 108)]:
        assert P.upper(-v) * 2**d < 1
    assert all(
        inflation(grade(i, h)[0]) < F("1.2")
        for h in [0, 1]
        for i in range(1, 9 if h else 11)
    )


if __name__ == "__main__":
    prove()
    if len(sys.argv) > 1:
        from outercheck import check

        check(sys.argv[1:], inflation)
