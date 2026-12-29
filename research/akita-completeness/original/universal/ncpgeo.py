from fractions import Fraction as F


def checks():
    rows = (*range(6), *range(7, 12))
    for k in range(512):
        fixed = {(k + 512 * i) // 48 for i in range(24)}
        opened = {
            (k + 512 * i - 12288) // 32
            for i in range(24, 31)
            if 14400 <= k + 512 * i < 15776
        }
        assert len(fixed) == 24 and len(opened) <= 3
        for r in rows:
            sets = []
            for a in range(4):
                m = 64 * r + 16 * a
                terms = [
                    j
                    for j in range(14)
                    if not (m + j) % 3
                    and (m + j) // 3 != 255
                    and (m + j) // 3 not in fixed
                ]
                assert len(terms) in (3, 4, 5)
                sets.append(
                    all(len({(i >> s) & 1 for i in terms}) == 2 for s in range(4))
                )
                for i in terms:
                    c = (m + i) // 3
                    assert any(
                        (256 * b + c - 16768) % 11 == 0 and b not in opened
                        for b in range(66, 109)
                    )
            assert (sets[0] or sets[3]) and (sets[1] or sets[2])
    q = 2**32 - 99
    A = F(257, 256) ** 1280
    Z = A / 8**144
    R = A / 8**48
    J = F(1024, q**8) + F(8, q**4) * (2 * Z + 8 * R) + Z**2
    assert 2 * (q * q - 1) * J < F(1, 2**180)
    assert F(2 * 11 * 64 * 512 * 4096, 2**180) < F(1, 2**148)
    assert (F(4097, 4096) ** 44) * F(2**32, q) ** 88 < F("1.02")


if __name__ == "__main__":
    checks()
