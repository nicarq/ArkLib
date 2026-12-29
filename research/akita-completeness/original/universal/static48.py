from fractions import Fraction as Q
from math import comb

from dag80 import check
from suffix import window

assert __debug__
R = {0, 4, 10}
C = {
    c
    for c in window(66) | set(range(4, 32))
    if all((3 * c + u) // 64 not in R for u in range(3))
}
B = [66, 67, 68, 69, 107, 108]
assert len(C) == 176
assert all(C <= window(i) | set(range(4, 32)) for i in B)
for j in range(8):
    exposed = []
    for c in C:
        a = 8 * (256 * 67 + c - 16768) + j
        if c + (j + 10 - a % 11) // 8 not in C:
            exposed.append(a % 11)
    assert len(exposed) <= 3 and all(k < 8 for k in exposed)
assert Q(257, 256) ** 3 < Q(2) ** 1
s = 2554 + 48 * 128
boundary = {c for c in C if any(c + j not in C for j in [-2, -1, 1, 2])}
assert len(boundary) == 16
for t in range(1, 247):
    a = (len(C) - 67) * t
    r = a - (s * t // 128 if t < 128 else s)
    if 64 <= t < 128:
        bad = a - (s - 48 * 64) * t // 128 - 48 * 64
        assert 2 * bad - 32 * (2 * t - 65) >= 166
        assert Q(257, 256) ** (3 * t) < 8
    if t > 8:
        assert 2 * r - 32 * (2 * t - 1) >= 190
        assert Q(257, 256) ** (3 * t) < 128
        continue
    assert 46 * r // 10 - 32 * (2 * t - 1) - 5 * t >= 156
for d in range(11):
    good = sum(
        all((d + (j % 2048) // 256) % 11 < 8 for j in range(16 * k - 8, 16 * k + 8))
        for k in range(128)
    )
    assert good >= 79
m = sum(Q(comb(79, j) * comb(49, 31 - j), 2 ** (98 + 3 * j)) for j in range(32))
assert 256 * 2 ** (3 * 22) * m**6 < Q(1, 2**161)
n = 22
z = sum(
    (-1) ** k * comb(n, k) * comb(n * 7 // 2 - 8 * k + n - 1, n - 1)
    for k in range(n * 7 // 16 + 1)
)
assert (Q(z, 8**n) * Q(257, 256) ** n) ** 10 < Q(1, 2**46)
assert Q(257, 256) ** (2 * 16 * 22) < 32
b = lambda j: Q(1, 1 << j)
assert 2 * (
    b(162) + Q(202, 100) * (b(161) + 8 * 4 * b(156) + 246 * 4 * b(183) + 7 * 8 * b(163))
) < b(148)
check()
print("static 48 passed")
