from fractions import Fraction as F

from nblocks import params
from ncurve import choices
from nprior import PROFILES
from nprior import params as old
from nquart import groups


def structural():
    assert sum(groups.values()) == 512
    for c in range(256):
        assert (48 * c + 32) // 1024 == (48 * c + 47) // 1024
    for k in range(1024):
        for r in range(12):
            p = k + 1024 * r
            assert (p // 16 % 3 == 2) == (r % 3 == (2 - k // 16) % 3)
    for j in range(4095):
        hits = sorted({(11 * j + i) // 8 for i in range(11)})
        assert len(hits) <= 3
        exposed = [(r - 141) % 256 for r in hits if not 129 <= r % 256 <= 140]
        assert exposed == sorted(exposed)
    x = F("1.785")
    assert (x - F(7, 4)) * (x - F(7, 8)) > F(1, 32)
    assert 2 * x < 3 * F(6, 5)
    assert F("1.764") ** 2 > 2 + F(10, 9)
    assert F("1.415") ** 2 > 2
    assert (F("1.764") + F("1.415") / 5) ** 2 + (4 + F(10, 9)) / 25 < F("4.5")
    assert 17**2 + F(57**2, 25) <= 21**2
    assert 114**2 * 64 > 818745
    assert 465**2 > 112 * 30 * 64
    assert F("1.10") * (F("1.04") + 81 * F("1.01") / 256) < F("1.50")
    for n in range(1, 4):
        for d, z in choices(n):
            assert 0 < d <= 1 and z >= 1


def arith():
    for idx in range(len(PROFILES)):
        p, e = params(idx)
        a, b = old(idx)
        for i in range(2, 163, 2):
            t, v = p(i), a(i)
            assert all(x <= y for x, y in zip(t, v))
            assert t[1] >= p.nonresponse_cap and t[2] > t[3] and min(t) > 0
            if i <= 110:
                assert e(i) == b(i)
    print("geometry and scalar checks passed")


if __name__ == "__main__":
    structural()
    arith()
