from fractions import Fraction as F
from math import comb
from gains import Q
from support import base, allp, interval


def check():
    pos = 50688 + 65536 + 8192
    assert (128 + pos // 2048, pos % 2048) == (188, 1536)
    for d in range(4):
        for lane in range(0, 16, 4):
            u = pos + d * 128 + lane
            assert u % 16 == lane and 128 + u // 2048 == 188
    for p in range(832, 840):
        assert any(
            (p + 1024 * b) // 48 == 188 and (p + 1024 * b) // 16 % 3 == 0
            for b in range(12)
        )
    for j in range(32):
        for b in range(8):
            for k in range(2):
                for t in range(128):
                    assert (
                        2048 * j + 256 * b + 128 * k + t
                        == 128 * (16 * j + 2 * b + k) + t
                    )
    rho = F(2**32, Q)
    e0 = rho**256 * F(1, 2 ** (4 * 115)) + F(1, 2**12000)
    e1 = max(
        rho ** (128 * (d + 1)) * F(2 ** (256 * d), 2 ** (2 * 115 * (d + 1)))
        for d in range(1, 9)
    )
    assert e1 + e0 < F(1, 2**21)
    coeff = F(Q // 4096 + 1, Q)
    sparse = F(sum(comb(121, j) for j in range(24, 32)), 2**98)
    g = 2149 * (1 - e1 - e0 - coeff) * (1 - sparse)
    print(
        "one-lane rank loss bound",
        float(e1 + e0),
        "four-digit zero bound",
        float(coeff),
        "gain",
        float(g),
    )
    assert g > 1474
    for edge in range(2):
        f0 = {(48 * (152 + edge + k) + i) % 1024 for k in range(32) for i in range(16)}
        aset = interval(240, 256) | interval(288, 304) | interval(336, 352)
        remaining = allp - base - f0 - aset
        assert remaining == interval(80, 96) | interval(384, 400) | interval(832, 840)
    assert min(i for i in range(1024) if (16768 + 11 * i) // 256 >= 82) == 384
    print("opposite sizes by test", 472, 480, 496, 512)


if __name__ == "__main__":
    check()


def sparse():
    cut = 256 * 82
    assert cut == 16768 + 11 * 384
    for i in range(384):
        rows = {r // 256 for r in range(16768 + 11 * i, 16768 + 11 * (i + 1))}
        assert rows <= set(range(65, 82))
        assert len({r % 256 for r in range(16768 + 11 * i, 16768 + 11 * (i + 1))}) == 11
    for k in range(115, 256):

        def fail(R):
            free = 2 if R == 1 else 4 * R - 3
            return F(Q**4 * 16 ** (8 * k * (2 * R - 1)), Q ** (free * k))

        assert max(fail(1), fail(2)) < F(1, 2**3500)
    assert 16**16 < Q**4
    assert F(2**33, Q) ** 512 / F(8**2048) < F(1, 2**5631)
    assert 2149 * (1 - F(2**32, Q) / 8) * (1 - F(1, 2**3498)) > 1474
    print(
        "B1 group 2 four-site test with six occupied early columns, rank loss below 2^-3500"
    )


def other():
    rho = F(2**32, Q)
    start = 50688 - 11 * 256
    assert (128 + start // 2048, start % 2048) == (151, 768)
    s = F(sum(comb(121, j) for j in range(24, 32)), 2**98)
    assert F(2149, 4) * (1 - s) * (1 - F(Q // 8**5 + 1, Q)) > 368
    step = F(Q * 8**16, Q**4)
    assert step / (1 - step) < F(1, 2**47)
    assert 2149 * (1 - s) * (1 - F(1, 2**47) - rho**16 / F(4**16)) > 1474
    assert 50688 + 65536 == 56 * 2048 + 1536
    assert (50688 + 65536 + 26 * 256) // 2048 + 128 == 188
    start = 256 * 11 + 2048 * 7
    assert (128 + start // 2048, start % 2048) == (136, 768)
    assert 64 - len(range(1, 40)) < 41
    for a in range(1, 2048):
        for u in range(32, 1249, 32):
            h = u if u < 2048 - a else u - 1
            assert 0 <= h < 1280 and h % 16 in (0, 15)
            assert (u <= h and h - u < a < 2048 - u) or (
                u > h and 2048 - u <= a <= 2048 - u + h
            )
    assert F(2149, 4) * (1 - s) * (F(1, 2) - F(32792826, 10**10)) * (1 - rho / 4) > 137
    print("H0, D0 high, B0 slice 7 high and nonconstant A0 locations confirmed")


if __name__ == "__main__":
    sparse()
    other()
