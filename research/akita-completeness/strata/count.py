from fractions import Fraction as F

from layout import Q

SIGNS = 64
ALPHABET = 16 * 127**4 - 99
TRANSFER = F(251, 250)


def power(x):
    assert 0 < x < 1
    n = x.denominator.bit_length() - x.numerator.bit_length()
    return n - int(x * 2**n >= 1)


def early():
    assert 2 * 99 * 512 * 2048 < ALPHABET < Q
    assert 2 * 2048**2 < Q and 1024 * 51 * 64 < Q // 2
    fee = F(0)
    for lo, hi, dim, phases in [(127, 15, 17, SIGNS), (128, 16, 18, 1)]:
        margins = []
        for r in range(60):
            p = t = 0
            for c in range(2560):
                if 256 * r <= 30 * (c // 5) and 6 * c + 6 <= 256 * (r + 1):
                    if c % 5 == 4:
                        t += 1
                    else:
                        p += 1
            den = (lo**p * hi**t) ** 2048
            margin = den.bit_length() - 1 - 3 * 2048 * (r + dim)
            assert margin > 0 and 2 ** (margin + 3 * 2048 * (r + dim)) <= den
            margins.append((margin, r, p, t))
        rank = 4 * phases * Q ** (256 + 56) * sum(F(1, 2**m) for m, r, p, t in margins)
        print(
            "dimension, tight response row (bits, row, lower, top)",
            dim,
            min(margins),
            "raw exponent",
            power(rank),
        )
        fee += rank
    for l, h in ((0, 32), (32, 60)):
        cols = [
            6 * c % 256
            for c in range(2560)
            if c % 5 != 4 and 256 * l <= 6 * c < 256 * h and 6 * c % 256 <= 250
        ]
        n = len(cols) - len(set(cols))
        assert n == (949 if l == 0 else 815)
        cost = F(2 * SIGNS * Q**128, 127 ** (16 * n))
        fee += F(1, 2 ** power(cost))
        print("E1 interval, differences, exponent", l, h, n, power(cost))
    return fee * 2**100


def inputs():
    assert 282 * 5 >= 1408 and 512 - 282 == 230
    assert 128**1023 * 2**198 < Q**230
    tail = F(2048, 2 ** (198 * 2048))
    rank = early()
    orbit = F(2 * SIGNS * Q**56, ALPHABET**64)
    fresh = F(2 * 5, Q**8)
    print(
        "tail, early after Markov, signed E0, fresh E0",
        *map(power, (tail, rank, orbit, fresh)),
    )
    split = tail + rank
    full = split + orbit + fresh
    print("joint exception exponent, split and all", power(split), power(full))
    assert split * 2**41114 < 1 and full * 2**246 < 1


def ranks():
    eta = F(2 * ((Q + 7) // 8 + 2), Q)
    minors = 2 * 128 * (12 + 11) * eta**256
    assert 2 ** (32 * 2048) < 2 * Q**2048
    short = F(4, 8**2048)
    long = 2 * F(8**17, Q**2) ** 2048
    later = 2 * 38 * F(8**115, Q**22) ** 2048
    print("determinants, short, long, fresh", *map(power, (minors, short, long, later)))
    assert 2 ** (32 * 44 * 512) * 251 * 200 < Q ** (44 * 512) * 250 * 201
    atom = F(5 * 8**10, Q)
    delta = 128 * atom**176 / (5**16 * 8**33)
    assert delta < 128 * atom**128 / 5**49
    print("block 14, two estimates", power(delta), power(128 * atom**128 / 5**49))
    union = F(1, 2**128) + F(1, 2**100) + minors + short + long + later
    assert TRANSFER * union < F(1, 2**94)
    return union


def strips():
    assert 59 * 11 > 639 and 128 * 11 == 1408
    assert 2 ** (32 * 64 * 2048) < 2 * Q ** (64 * 2048)
    ratio = F(Q**48, 8**640)
    aux = 2 * ratio / (1 - ratio)
    for d, h in ((2047 + 511, 8), (2047 + 511 + 255, 9)):
        n = Q**128 * 16**d + 2 * Q**64 * 256**d
        cost = F(n**2 * 8 ** (256 * (88 - 8 * h)), Q**2048)
        assert cost < F(1, 2**260)
        print("strip rank, slots, pair exponent", d, h, power(cost))
    raw = 40 * F(3, 2**130)
    print("auxiliary bank and forty strips", power(aux), power(raw))
    return aux + raw


def quotient():
    unknown = set(range(129, 141)) | set(range(151, 153)) | set(range(184, 195))
    table = []
    for a in range(10):
        cells = set(range(16, 216)) - unknown - set(range(64 * a, 64 * a + 53))
        w = 110 - 11 * (a < 3)
        table.append((len(cells), w, len(cells) - w))
    gap = min(t[2] for t in table)
    assert gap == 23
    dimension = 2 * 2047 + 5 * 511 + 255
    assert dimension == 6904
    ratio = F(Q**2, 16 ** (8 * gap))
    rank = 20 * 16**dimension * ratio**42 / (1 - ratio)
    assert 128 + 3 * 41 - 255 == -4
    mixing = F(5, Q**2)
    print("first B1 tables", table)
    print("rank threshold, high rank and mixing", 41, power(rank), power(mixing))
    return rank + mixing


def prices():
    ordinary = 24 * 20 * Q**64 * F(33**2, Q) ** 1024
    block15 = F(10 * Q**128 * (33**2) ** (2047 + 9 * 511 + 5 * 2048), Q**8192)
    raw = ranks() + strips() + ordinary + block15 + quotient()
    print(
        "ordinary groups, block 15, selected total",
        power(ordinary),
        power(block15),
        power(TRANSFER * raw),
    )
    assert TRANSFER * raw * 2**59 < 1


if __name__ == "__main__":
    inputs()
    prices()
