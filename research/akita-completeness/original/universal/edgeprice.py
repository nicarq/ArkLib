from fractions import Fraction as F

assert __debug__


def peak(radix, modulus):
    h = [1]
    for _ in range(44):
        h = [sum(h[max(j + 1 - radix, 0) : j + 1]) for j in range(len(h) + radix - 1)]
    if modulus:
        h = [sum(h[r::modulus]) for r in range(modulus)]
    assert sum(h) == radix**44
    return max(h)


def check(modulus, millibits):
    z = peak(8, modulus) ** 10 * peak(4, modulus)
    assert z**1000 * 2 ** (11 * millibits) < (8**10 * 4) ** 44000
    return F(millibits, 1000)


full = check(0, 5162)
lo = check(16, 3996)
lm = check(256, 5162)
for r in (0, 1, 2, 3, 4, 5, 10, 11):
    C = range(64 * r // 3, (64 * r + 63) // 3 + 1)
    H = F(0)
    for c in C:
        subset = tuple(j for j in range(3) if 64 * r <= 3 * c + j < 64 * (r + 1))
        H += {(0, 1, 2): full, (0,): lo, (0, 1): lm, (1, 2): full - 4, (2,): 0}[subset]
    h = 2048 * H - 1
    a = int((h - 4097 - 171) / 4)
    print(r, float(H), int(h), a)
    assert h - 4097 - 4 * a > 171
