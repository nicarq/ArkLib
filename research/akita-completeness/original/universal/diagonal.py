from fractions import Fraction as F

assert __debug__
q = 2**32 - 99


def digit_bound():
    def col(n):
        return F(sum((n - abs(i)) ** 2 for i in range(1 - n, n)), n**4)

    assert 2 * 14**2 < q
    assert (q * F(2**32, q) ** 4 * col(8) ** 10 * col(4)) ** 1000 * 2**6277 < 1


def verify():
    digit_bound()
    assert 2 * 64**2 < q
    for t, r in [(78, 25), (86, 26), (93, 27), (101, 28)]:
        p = 15808 + 128 * t
        assert p // 1024 == (p + 127) // 1024 == r
        H = {i // 16 % 64 for i in range(p, p + 128)}
        a = (256 * t - 16768) * 8
        A = [
            i
            for i in range((a + 10) // 11, (a + 2048) // 11)
            if i // 8 >= 256 and (i // 8 >= 640 or i // 8 % 64 not in H)
        ]
        assert len(A) >= 185
        assert all(a <= 11 * i and 11 * i + 10 < a + 2048 for i in A)
        assert len({i // 512 for i in A if i // 8 < 640}) <= 1
        print(t, r, len(A), sorted({i // 512 for i in A if i // 8 < 640}))
    n = 185 * 256
    assert F(6277 * n, 4000) - 16 * (2048 + 15 * 128) > 10800
    assert q**384 > 2**12000
    assert 4 * (F(1, 2**10800) + F(1, 2**12000)) < F(1, 2**10000)
    assert F(1, 2**10000) + F(1, 2**217) < F(1, 2**216)
    print("40 pinned products below 2^-10000, 50 marginal below 2^-216")


if __name__ == "__main__":
    verify()
