from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
D = 2048
rho = F(2**32, q)
assert rho**D < 2
eta = F(1000000002, 10**9)
assert q**2304 * 100 > 99 * 2 ** (32 * 2304)


def geometry():
    off = 6 * 2560 + 11 * 1024 // 8 + 11 * 1024
    assert divmod(off, 256) == (109, 128)
    p = 128 * D

    def step(n, c, z):
        nonlocal p
        p += n
        assert divmod(p, D) == (c, z)

    step(11 * 256, 129, 768)
    step(11 * D, 140, 768)
    step(11 * 7 * 256, 150, 0)
    step(11 * 256, 151, 768)
    step(11 * 256, 152, 1536)
    assert (171 * D - p) // 2048 == 18
    assert -((p - 171 * D) // 2048) == 19
    step(32 * 2048, 184, 1536)
    step(32 * 256, 188, 1536)
    step(22 * 128, 190, 256)
    assert (192 * D - p) // 128 == 30
    step(32 * 128, 192, 256)
    step(32 * 128, 194, 256)
    step(22 * 64, 194, 1664)
    for r, a, b in [(6, 128, 149), (7, 150, 170), (8, 171, 191), (9, 192, 213)]:
        assert [c for c in range(256) if 0 <= 3 * c - 64 * r < 64] == list(
            range(a, b + 1)
        )
    assert 171 * D - (152 * D + 1536) == 18 * 2048 + 512
    assert 32 * 2048 // 128 == 512
    assert 256 * 32 // 128 == 64
    assert (8192 * 8) % D == 0
    assert 255 * 8 * 11 < D * 11
    assert sum(1 for i in range(6 * 64, 7 * 64) if i % 3 == 0) == 22


def main():
    geometry()
    m = 8 * (11 - 8)
    high = 2 * sum(F(1, 2 ** (2 * m * r - 32 * (r - 1))) for r in range(64, 256))
    reduced = 2 * (
        2 * F(1, 2 ** (2 * m * 128 - 32 * 128)) + F(1, 2 ** (2 * m * 256 - 32 * 256))
    )
    assert high + reduced < F(1, 2**1000)
    defect = F(2**512, q**21 - 1)
    r6 = 20 * q**64 * F(2 ** (8 * 94), q**94)
    r7 = 20 * q**64 * F(2 ** (8 * (192 + 255)), q**192)
    r7b = 20 * q**64 * F(2 ** (8 * 256 + 14 * 256), q**256)
    v = 2 * (2 * F(q**64, 2 ** (64 * 64 - 450)) + F(q**128, 2 ** (128 * 64 - 450)))
    r8 = 18 * q**64 * F(2 ** ((8 + 19) * 450), q**450)
    r8b = 18 * q**64 * F(2 ** ((8 + 19) * 256 + 2 * 128), q ** (256 + 128))
    assert max(r6, r7, r7b, v, r8, r8b) < F(1, 2**190)
    assert eta * (1024 * (high + reduced) + defect + r6 + r7 + r7b + v + r8 + r8b) < F(
        1, 2**159
    )
    assert eta * rho ** (128 * 10) < F(1001, 1000)
    print("active packets, rank 8, R6–8 at one choice each <2^-159")


if __name__ == "__main__":
    main()
