from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
Q = q**4
assert (Q - 1) % 11 != 0
point = F(2 * 15**4, Q) ** 2 + 2 * F(15**8, Q) ** 2
assert 15808 - 15 * 1024 == 28 * 16
assert 32 * 16 - 28 * 16 == 64
assert (64 - 32) * 16 == 64 + 128 * 3 + 64
for a in (66, 98):
    assert len({(256 * b - 16768) % 11 for b in range(a, a + 11)}) == 11
    assert a % 32 == 2 and a * 32 % 1024 == 4 * 16
assert 256 * 32 == 4 * 2048 and 2048 * 32 == 32 * 2048
opening = F(8 ** (11 * 128 * 8), q**2048)


def price(p, e, atom):
    return sum(2 * q ** (64 * s) * 2 ** (4 * p + (8 // s) * e) * atom for s in (1, 2))


bounds = [
    price(2048, 0, opening),
    price(2048, 2047 + 255, opening),
    price(3072, 2047, F(1, q**1024)),
    price(4096, 2047 + 255, opening * q**256 / q**1024),
]
for d in range(3072, 10241, 1024):
    bounds.append(price(d + 2048, 2047, F(1, q ** (d // 2))))
assert max(bounds) < F(1, 2**2048)
assert point + F(1, 2**1136) + 20 * max(bounds) < F(1, 2**185)
print("two complete opening rows, including the mixed product")
