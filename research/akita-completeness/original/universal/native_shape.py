from math import comb

assert __debug__
assert comb(64, 31) * comb(33, 10) >= 2**87
assert 2 * (8**6 - 1) // 7 < 112347
assert 4096 * 2 * 84 * comb(65, 2) < 2**31
print("joint selected shape failure < 2^-225")
