from fractions import Fraction

q0 = 2**32 - 99
atom = Fraction(4310388124879127346294362976003323888, q0**4)
assert atom**16 < Fraction(1, 2**100)
assert atom**32 < Fraction(1, 2**200)

selection = Fraction(251, 250)
support_tests = 36 * 4 * 512 * 2 * 9 * 8 * 2
comparison = (
    selection * 10 * support_tests * (Fraction(48, 2**98) + Fraction(2**94, 2**196))
)
assert comparison < Fraction(1, 2**64)

spaces = 36 * 512 * 4 * 512 * 9 * 512 * 8
paths = 36 * 512 * 4 * 512 * 4 * 256 * 4
assert selection * (spaces + paths) * Fraction(1, 2**137) < Fraction(1, 2**96)
print("Verified local comparison and rank charges")
