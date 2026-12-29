from fractions import Fraction
from math import comb

assert __debug__
q = 2**32 - 99
Q = q**4
assert comb(12, 2) == 66
sizes = []
for axis in range(12):
    starts = [v for v in range(4096) if not v >> axis & 1][:66]
    vertices = {v + s * (1 << axis) for v in starts for s in range(2)}
    assert len(vertices) == 132
    slots = [
        (256 * b - 16768 + v // 16, v % 16) for b in range(96, 108) for v in vertices
    ]
    assert len(set(slots)) == len(slots)
    indices = {slot // 11 for slot, h in slots}
    assert min(indices) >= 0 and max(indices) < 1024
    sizes.append(len(indices))
assert max(sizes) == 34
for offset in range(11):
    assert sum((offset * 8 + k) % 11 != 10 for k in range(8)) >= 7
    assert len({(offset * 8 + k) // 11 for k in range(8)}) <= 2
edge = 2 * 12 * 66**2 * Fraction(5 * 8**10, q) ** 64 * Fraction(2, 8**112)
point = 2 * Fraction(12 * 22 + 2**12, Q**2)
assert edge < Fraction(1, 2**297)
assert point + edge < Fraction(1, 2**242)
print("native projections", sizes, "combined below 2^-242")
