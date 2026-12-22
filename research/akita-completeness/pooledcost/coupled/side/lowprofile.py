from fractions import Fraction as F
from math import ceil
from parity import fits, window, uniform

Q = 2**32 - 99
DENSITY = F(2**32, Q) ** 256
SEL = F(1003291, 10**6)
BAD = F(1, 2**44000)
THRESHOLDS = [x * x for x in range(9)]
SNAP = 10**9


def ceilq(x):
    return F(ceil(SNAP * x), SNAP)


def parameters():
    assert pow(Q, 128, 512) == 1 and pow(Q, 64, 512) != 1
    assert pow(Q, 1024, 4096) == 1 and pow(Q, 512, 4096) != 1
    assert 2 * 7**2 < Q
    assert F(8**2048, Q**1024) < 1
    assert Q**256 * F(8**2048, Q**1024) ** 2 < BAD
    e9 = ceilq(fits(9) * DENSITY + BAD)
    e9prime = ceilq(max(window(9, s) for s in range(8, 128, 8)) * DENSITY + BAD)
    e12 = ceilq(fits(12) * DENSITY + BAD)
    e16 = ceilq(fits(16) * DENSITY + BAD)
    print("bias ceilings", *(str(e) for e in (e9, e9prime, e12, e16)))
    assert e16 < e12 < e9prime < e9
    return [(e16, e16), (e9prime, e12), (e9, e12)]


def tilt(c, e, small):
    a = (1 + c) / 2
    single = 31 * (1 - a) * a**30
    return ceilq(e + (1 - e) * uniform(c) - (e - small) * single)


def check_layout():
    for b in range(8):
        cover = []
        for t in range(32):
            base = 128 * 2048 + 50688 + 2048 * t + b * 256
            c, x = divmod(base, 2048)
            assert c == 152 + (6 + b) // 8 + t and x + 256 <= 2048
            plane = x // 256
            for k in range(16):
                a = 8 * k
                p = (48 * c + k) % 1024
                j = (3 * p) % 512
                cover.append(j)
                assert (171 * j) % 512 == p % 512
                assert (k * 8 - 16 * plane) % 128 in range(0, 128, 8)
                for tap in range(8):
                    for shift in range(9):
                        v = (a - 16 * plane - shift) % 128
                        assert 16 * ((a + tap - v) % 128) == x + 16 * (shift + tap)
                assert (
                    (c in [152, 184])
                    == (p % 512 // 16 == 8)
                    == (j in range(384, 430, 3))
                )
        assert sorted(cover) == list(range(512))
    print(
        "verified slot coverage, edge group and interior shifts on all 4096 b,j pairs"
    )
