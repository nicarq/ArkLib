from fractions import Fraction

q = 2**32 - 99
assert 7 * 1024 - 2 * 575 == 6018
assert 2 * 128**2 < q
assert 2 * 64 + 447 == 575
assert 2 * 64 + 575 - 712 == -9
assert 14 - 7 == 7
digits = range(-8, 8)
counts = {z: sum(x + y == z for x in digits for y in digits) for z in range(-16, 15)}
assert -2 * q < -16 * (16**8 - 1) // 15
assert 14 * (16**8 - 1) // 15 < q
for c in (0, 1):
    allowed = {z for z in counts if (c - z) % 16 == 0}
    assert all(counts[z] <= 15 and (c - z) // 16 in (0, 1) for z in allowed)
for d, nd in counts.items():
    for e, ne in counts.items():
        if (d + 16 * e + q) % 256 == 0:
            assert nd <= 12 and ne <= 9
assert 12 * 9 * 16**6 < 15**8
cost = (
    Fraction(1, q**9) + Fraction(129**1150, q**960) + q**64 * Fraction(15**8, q) ** 6018
)
assert 12 * cost * 2**280 < 1
print("Common scalar, carry and recomposition estimates verified.")
