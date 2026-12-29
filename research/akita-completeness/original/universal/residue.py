assert __debug__
from fractions import Fraction
from math import comb


def collision(dim):
    pairs = sum(
        comb(dim, j) * comb(k, k // 2) * comb(128 - k, 31 - k // 2)
        for j in range(min(62, dim) + 1)
        for k in [j + j % 2]
    )
    return min(Fraction(1), Fraction(pairs, 2**196))


low = sum(
    5 * 2 ** (a + 48) * collision(128 - a) * collision(min(48, 128 - a)) ** 4
    for a in range(128)
)
medium = Fraction(2 ** (255 + 48), 2 ** (98 * 5))
high = Fraction(2**512, 2 ** (129 * 5))
assert low < Fraction(1, 2**157)
assert low + medium + high < Fraction(1, 2**132)
for k in range(0, 62, 2):
    assert comb(k, k // 2) * comb(128 - k, 31 - k // 2) >= comb(
        k + 2, k // 2 + 1
    ) * comb(126 - k, 30 - k // 2)
for j in range(1024):
    rows = [(1024 * r + j - 15808) // 128 for r in range(24, 29)]
    assert min(rows) >= 66 and max(rows) <= 108
    assert len({t % 11 for t in rows}) == 5


def weighted(alphabet, base):
    def mgf(w):
        return sum(base ** (w * i * i) for i in alphabet) / len(alphabet)

    return mgf(1) ** 32 * mgf(2) ** 96 / base**11700


a = Fraction(1035, 1000)
even = range(-8, 8, 2)
odd = range(-7, 8, 2)
for w in (1, 2):
    assert sum(a ** (w * i * i) for i in even) >= sum(a ** (w * i * i) for i in odd)
assert weighted(even, a) < Fraction(1, 2**162)
assert weighted(range(-8, 8), Fraction(1046, 1000)) < Fraction(1, 2**194)
assert Fraction(101, 100) ** 2 * 1024 * (
    Fraction(1, 2**162) + Fraction(1, 2**163)
) + Fraction(1, 2**677) < Fraction(1, 2**151)
print("Five marginal rows, threshold 11700 per low cell, total loss below 2^-151.")
joint_low = sum(
    9 * 2 ** (2 * (a + 48)) * collision(128 - a) * collision(min(48, 128 - a)) ** 8
    for a in range(128)
)
joint_medium = Fraction(2 ** (2 * (255 + 48)), 2 ** (98 * 9))
joint_high = Fraction(2**1024, 2 ** (129 * 9))
assert joint_low + joint_medium + joint_high < Fraction(1, 2**136)


def pair_weighted(alphabet, base):
    return weighted(alphabet, base) ** 2 * base**4000


a = Fraction(10232, 10000)
for w in (1, 2):
    assert sum(a ** (w * i * i) for i in even) >= sum(a ** (w * i * i) for i in odd)
assert pair_weighted(even, a) < Fraction(1, 2**161)
assert pair_weighted(range(-8, 8), Fraction(10282, 10000)) < Fraction(1, 2**194)
assert Fraction(101, 100) ** 2 * 512 * (
    Fraction(1, 2**161) + Fraction(1, 2**165)
) + Fraction(1, 2**155) < Fraction(1, 2**151)
print("Nine marginal pairs, threshold 19400 per low pair, total loss below 2^-151.")
