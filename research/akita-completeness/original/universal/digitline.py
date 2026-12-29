from math import isqrt

assert __debug__
q = 2**32 - 99
M = 16**8 + 1
iota = 983270775
assert iota**2 % q == q - 1
assert M == q + 100 and q % 5 and q % 2
assert 2 * (2 * 8 * 15**2) ** 2 < q
assert 7 * (16**8 - 1) // 15 < q // 2
assert 7 * (16**8 - 1) // 15 - q + 1 >= -8 * (16**8 - 1) // 15
assert pow(q, 1024, 4096) == 1 and pow(q, 512, 4096) != 1
assert pow(q, 4, 16) == 1 and pow(q, 2, 16) != 1
length = 1 + isqrt(2 * q)
assert length * 2**15 < q
assert q > 2**30
for signs in (1, 2):
    assert 15 * 2 * 128 * signs - 32 * 64 * signs >= 1792
    assert 30 * 128 * signs - 32 * 64 * signs >= 1792
assert 24 * 2 * 2 * 3 * 2**1770 < 2**1792
print(length)
