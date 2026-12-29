from fractions import Fraction as Q

from adapt import grade
from maskgrade import grades, six
from packlaw import checks, upper

assert __debug__

ordinary = [
    (12, 85, 154),
    (26, 82, 145),
    (45, 76, 128),
    (55, 70, 115),
    (70, 64, 96),
    (80, 58, 84),
    (90, 52, 74),
    (100, 49, 64),
    (110, 43, 54),
    (120, 40, 47),
    (140, 34, 35),
    (150, 31, 30),
]
critical = [
    (5, 49, 150),
    (15, 46, 146),
    (26, 44, 142),
    (45, 36, 134),
    (80, 20, 122),
    (150, 13, 105),
]


def rate(b, u, bad):
    g, h = grades[b], six[b]
    n = 9500 if bad else 10500
    k, l = checks[b]
    return grade(
        n,
        g[2] if bad else h[2],
        g[-2] if bad else (g[-2], h[-2]),
        [11, 8, 15, 14, 10, 16, 13],
        Q(u, 100),
        bad=bad,
        alpha=Q(0),
        grid=[n],
        mu=g[-1] if bad else (g[-1], h[-1]),
        tight=True,
        separated=True,
        bases=(k, k if bad else l),
    )


def validate():
    for b, (k, h) in checks.items():
        for a, t in ((grades[b], k), (six[b], h)):
            assert upper(a[-1], a[-2], t)
    for table, c, mult in ((ordinary, 15, 1), (critical, 5, 2)):
        past = 0
        total = Q(0)
        for b, u, e in table:
            assert b > past
            total += min(1, Q(c, 2**past)) * mult * Q(1, 2**e)
            past = b
        total += Q(c, 2**past)
        assert total < Q(1, 2**145)
        print("relative to 2^-144", float(total * 2**144), flush=True)


if __name__ == "__main__":
    validate()
    for table, bad in ((ordinary, False), (critical, True)):
        for b, u, e in table:
            x = rate(b, u, bad)
            assert x >= e, (b, bad, float(x), e)
