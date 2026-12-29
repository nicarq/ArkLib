from math import comb

assert __debug__


def shared(n, weight, d0, d1, common):
    listing = 522 if common else 0
    for d, w, e in [(d0, 4, 128), (d1 // 2, 8, 64)]:
        degree = comb(d + e - 2, e - 1).bit_length() + int(w == 8)
        K = w * (d + e - 1) + degree
        p = (
            (weight - 322 - listing - 1 - (n + 1) * (30 + degree)) // ((n + 1) * w)
            - e
            + 1
        )
        assert p >= 0
        assert weight > listing + 322 + (n + 1) * (w * (p + e - 1) + degree + 30)
        if p < d:
            saving = 512 * common + (p + 1) * (w // 4)
            assert weight > 322 + 10 * common + (n + 1) * (K + 30) - n * saving


def rank():
    assert 3 * 319 < 1024 and 4 * 255 < 1024
    assert 8 - 4 == 4
    for m in (8, 9, 10):
        for r in (4, 5, 6):
            if m - r > 4:
                continue
            b = min(3, m - r)
            if b <= r + 4 - m:
                assert (m, r) == (8, 6)
            else:
                assert 320 * (4 - m + 1 + r) <= 320 * (r - 3)
    assert 6 * 1132 + 2 * 1046 > 8 * 1102
    assert 8 * (320 + 127) + comb(446, 127).bit_length() == 3956
    assert 3 * 5888 > 4 * (3956 + 30) + 322
    assert 4 * (1045 + 127) + comb(1171, 127).bit_length() <= 5264
    assert 8 * (565 + 63) + comb(627, 63).bit_length() + 1 <= 5316
    assert 2**5264 + 2**5316 < 2**5317


if __name__ == "__main__":
    rank()
    assert 4 * 127 + 128 + 384 <= 1024
    assert 2 ** (31 - 27) >= 2
    assert 2**30 * (8 - 3) >= 2**26 * 8**2
    shared(3, 3 * 5888, 1045, 1131, True)
    shared(4, 4 * 5888, 1101, 1131, True)
    shared(1, 2 * 5888, 1186, 1186, False)
    shared(2, 2 * 11776, 1855, 1855, False)
    shared(2, 11776 + 5888, 1392, 1392, True)
    print("shared-cell and quotient bounds")
