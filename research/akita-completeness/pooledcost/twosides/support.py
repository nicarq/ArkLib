from fractions import Fraction as F
from math import comb, floor, ceil
from gains import Q

P0 = F(314, 1000)
C0 = 2149
M = F(74, 1000)
H = F(2, 10**14)
G = 1 - P0
T = G / (1 - 4 * (M + H))


def interval(start, end):
    return set(range(start, end))


plain = (
    interval(0, 64)
    | interval(192, 224)
    | interval(432, 752)
    | interval(768, 832)
    | interval(840, 1024)
)
a1 = interval(224, 352)
t109 = interval(64, 192)
b1 = interval(352, 416)
d1 = interval(416, 432)
tiny = interval(752, 768) | interval(832, 840)
allp = set(range(1024))


def layout():
    assert len(plain) == 664
    assert plain | a1 | t109 | b1 | d1 | tiny == allp
    assert sum(map(len, (plain, a1, t109, b1, d1, tiny))) == 1024
    assert 15808 + 128 * 109 == 29 * 1024 + 64
    assert 15808 + 128 * 110 == 29 * 1024 + 192
    for p in allp:
        cols = [
            [i // 48 for b in range(12) if (i := 1024 * b + p) // 16 % 3 == d]
            for d in range(3)
        ]
        for d, c in enumerate(cols):
            assert len(c) == 4
            assert all((48 * j + 16 * d + p % 16) % 1024 == p for j in c)
            assert len(set(j % 64 for j in c)) == 1
        assert all((1024 * b + p) % 16 == p % 16 for b in range(12))
        for d, c in enumerate(cols):
            assert all(j < 256 for j in c)
    for i in range(1024):
        j = (3 * i) % 512
        assert i % 512 == 171 * j % 512
    for r in (3, 4):
        f = [
            j for j in range(153, 184) if 256 * r <= 6 * j and 6 * j + 5 < 256 * (r + 1)
        ]
        assert len(f) >= 13
        print("F0 protected addresses", r, len(f), min(f), max(f))
    assert 32 * 109 % 1024 == 416
    assert 50688 // 2048 + 128 == 152
    assert 50688 % 2048 == 1536
    for b in range(8):
        for j in range(153, 184):
            t = j - 152 - (6 + b) // 8
            z = 50688 + 2048 * t + 256 * b
            assert (
                0 <= t < 32
                and (128 + z // 2048) == j
                and z % 2048 == 256 * ((6 + b) % 8)
            )
    for q in (128, 64):
        for i in range(q):
            for d in range(8):
                assert (q * d + i) % 4 == i % 4
    print(
        "plain, A1, T109, B1, D1, tiny",
        *[len(z) for z in (plain, a1, t109, b1, d1, tiny)],
    )


def activation():
    q0 = F(8**4096, Q**1024)
    b0 = Q**256 * q0 / (1 - q0)
    assert b0 < F(1, 2**12000)
    print("B0 single reduction union cap 2^-12000")
    t1 = max(
        F(Q**14 * 2 ** (256 * d + 2551), 2 ** (13 * 128 * (d + 1)))
        * F(2**32, Q) ** (128 * (d + 1))
        for d in range(1, 9)
    )
    assert t1 < F(1, 2**72)
    t1_zero = F(Q**14 * 2**511, 2 ** (13 * 256)) * F(2**32, Q) ** 256 + b0
    assert t1_zero < F(1, 2**2300) and t1_zero + t1 < F(1, 2**72)
    print("T109 conditional coverage cap 2^-72, or 2^-2300 if no B0 action")
    z0 = F(comb(64, 3), 2**35)
    assert z0 < F(13, 10**7)
    print("Z0 sparse lane maximum", float(z0))
    assert 37449 == sum(8**k for k in range(6))
    assert 2 * 41 * 2 * 64 < 37449
    e1 = 1 - F(2**32, Q) / 8 - F(11, Q**4)
    assert e1 * (1 - z0) > G
    assert e1 * (1 - b0 - 4 * F(1, Q**16)) > G
    q1 = F(Q * 16**16, Q**8)
    q2 = F(Q * 16**32, Q**8)
    assert 16**16 < Q**4
    assert max(q1 / (1 - q1), q2 / (1 - q2)) < F(1, 2**95)
    print("B1 groups 0,1 active quotient cap 2^-95")


q1 = interval(192, 224)
base = plain | interval(96, 160) | interval(352, 384) | d1


def report():
    g = floor(C0 * G)
    gc = floor(C0 * (1 - 4 * (M + H) - F(63, 1000)))
    aa = floor(C0 * T * (F(1, 2) - 4 * (M + H)))
    u = floor(C0 * G / 8)
    print("ordinary gain", g, "Q1 gain", gc, "A1 average", aa, "other field average", u)
    assert g == 1474 and gc >= 1370 and aa >= 427 and u >= 184
    print("ordinary selected upper", ceil(F(1003291, 10**6) * (14336 - g)))
    assert len(base) == 776
    min_g = (
        (len(base) - len(q1)) * g
        + len(q1) * gc
        + 128 * aa
        + (1024 - len(base) - 128) * u
    )
    print(
        "cover",
        len(base),
        "aggregate gain",
        min_g,
        "raw upper",
        1024 * 14336 - min_g,
        "selected upper",
        ceil(F(1003291, 10**6) * (1024 * 14336 - min_g)),
    )
    assert all(0 <= p < 1024 for p in base)
    print(
        "base counts",
        *[
            sum((p in base) + (p + 512 in base) == i for p in range(512))
            for i in range(3)
        ],
    )
    for edge in (0, 1):
        marked = {
            (48 * (152 + edge + k) + u) % 1024 for k in range(32) for u in range(16)
        }
        opposite = allp - marked
        assert len(marked) == len({p % 512 for p in marked}) == 512
        print(
            "edge",
            edge,
            "ordinary plus F0",
            len(base | marked),
            "opposite count",
            len(base & opposite),
            "unresolved",
            sorted({p // 16 for p in opposite - base}),
            "Q1 opposite",
            len(q1 & opposite),
        )
        print(
            "opposite positions by physical band",
            *[
                sum(
                    p in base and p in opposite and lo <= 3 * p % 512 < hi for p in allp
                )
                for lo, hi in ((0, 80), (80, 240), (240, 272), (272, 512))
            ],
        )
        for p in opposite - base:
            mid = [
                (p + 1024 * b) // 48 for b in range(12) if (p + 1024 * b) // 16 % 3 == 1
            ]
            if p // 16 != 52:
                assert any(152 + edge <= c < 184 + edge for c in mid)


if __name__ == "__main__":
    layout()
    activation()
    report()
