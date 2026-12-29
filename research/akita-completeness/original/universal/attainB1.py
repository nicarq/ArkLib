from fractions import Fraction

assert __debug__
q = 2**32 - 99
root = 2047 + 9 * 511 + 2 * 255 + 2 * 127
later = 2047 + 511
compression = 2 * 255 + 2 * 127
constant = root + later + compression
threshold = 12830
assert root == 7410 and later == 2558 and constant == 10732
slices = [range(110 * i // 4, 110 * (i + 1) // 4) for i in range(4)]
assert [i for group in slices for i in group] == list(range(110))
assert all(8 * 2048 * len(group) <= 1792 * 256 for group in slices)
assert all(256 * 8 * len(group) <= 256 * 2048 for group in slices)
assert Fraction(2**32, q) ** (28 * 2048) < 2
assert 32 * threshold // 4 - 4 * (threshold + constant) - 8192 >= 200
assert 220 * 1024 > 1024 * 8 + threshold
print("B1 uniform 256 words below 2^-199 if scalar excess >=", threshold)
projected = 19476
assert projected == threshold + root - compression
assert 32 * projected // 4 - 4 * (projected + root + later + root) - 8192 >= 200
