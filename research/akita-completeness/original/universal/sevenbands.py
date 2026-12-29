from fractions import Fraction as F

assert __debug__
q = 2**32 - 99


def peak(radix):
    h = [1]
    for _ in range(44):
        h = [sum(h[max(j + 1 - radix, 0) : j + 1]) for j in range(len(h) + radix - 1)]
    assert sum(h) == radix**44
    return max(h)


assert peak(8) ** 4 * 2**21 < 8**176
assert peak(4) ** 5 * 2**21 < 4**220
assert 99 * 744 * 256 < 2**31
assert q**128 + 2 * q**64 < 2**4097
assert (2560 * 6 * 2048 + 1024 * 256 * 11) == 16768 * 2048
assert 16768 + 11264 == 109 * 256 + 128
assert 57546368 <= (109 * 256 + 195) * 2048
assert (1 + 16 + 256) * 8 == 2184 and (1 + 16 + 256) * 7 == 1911
for r in (0, 1, 2, 3, 4, 5, 10, 11):
    C = range(64 * r // 3, (64 * r + 63) // 3 + 1)
    cols = range((64 * r + 2) // 3, (64 * r + 64) // 3)
    assert len(C) == 22 and len(cols) >= 20
    assert all((c < 128) == (r <= 5) for c in C)
    if r >= 10:
        assert C.start >= 195
    first = 66 if r <= 5 else 65
    groups = {}
    for c in C:
        for t in range(110):
            u = 256 * t + c - 16768
            assert (0 <= u < 11264) == (first <= t < first + 44)
            if 0 <= u < 11264:
                for j in range(8):
                    g, d = divmod(8 * u + j, 11)
                    assert groups.setdefault(g, t) == t
    assert len(groups) == 744
    tails = sum((8 * (g // 8) + (g + 1) % 8) not in groups for g in groups)
    assert tails == 72
    digits = set()
    for c in cols:
        assert all(64 * r <= 3 * c + i < 64 * (r + 1) for i in range(3))
        for t in range(first, first + 44):
            u = 256 * t + c - 16768
            for j in range(8):
                digits.add(divmod(8 * u + j, 11))
    assert len(digits) == 44 * len(cols) * 8
    assert sum(d == 10 for g, d in digits) * 11 == len(digits)
    a = (744 * 256 + 72 * 64) // 4
    entropy = len(cols) * 2048 * (10 * F(21, 4) + F(21, 5)) / 11 - 1
    charge = entropy - 4 * a - 4097
    print(r, first, first + 43, cols.start, cols.stop - 1, int(charge))
    assert charge > 11950
assert 8 * 7 * 2 < 2**7
