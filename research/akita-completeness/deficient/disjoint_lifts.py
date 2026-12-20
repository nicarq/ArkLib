from collections import Counter
from fractions import Fraction as F
from itertools import product

Q = 16**8
q = Q - 99
counts = Counter(a - b - c + d for a, b, c, d in product(range(16), repeat=4))
peak = counts[0]
assert peak == max(counts.values()) == 2736
p = F(peak, 16**3)
A = F(Q, q) ** 3 * p**8
C = F(13, 5)
ratio = F(max(n for v, n in counts.items() if abs(v) >= 14), peak)
assert 1 + 2 * ratio < C
assert 16**8 - 99 - 2 * (16**7 - 1) > 13 * 16**7
assert 2 * 30**2 < q
for r in range(2, 9):
    assert 3 * p ** (-r) < C**r
print("one-digit probability", p, "line correction at most", 1 + 2 * ratio)
for n, bits in [(128, 52), (256, 104)]:
    assert (A * C) ** n * (1 << (8 * bits)) < 1
    print("words", n, "bits", bits)
B3 = F(4310388124879127346294362976003323888, q**4)
assert 7 * B3**2048 * 2 ** (8 * 1600) < 1
assert 9 * B3**1024 * 2 ** (8 * 800) < 1
assert F(251, 250) * 10 * (F(2**94, 2**104) + F(48, 2**52)) < F(1, 64)
assert F(1, 2 ** (104 - 75)) + F(251, 250) * 10 * F(48, 2**52) < F(1, 2**28)
print("weighted comparison including the ten-row and early factors below 2^-28")

D = F(71, 25)
assert 16**8 + 1 > q and (16**8 + 1) % q == 100
assert 4 * 60**4 < q
assert all((n * 2 * 4**2) ** n < q for n in (3, 4))
rho = F(max(n for v, n in counts.items() if abs(v) >= 15) + counts[30], peak)
assert rho == F(43, 144)
for i in range(16):
    assert sum(n for v, n in counts.items() if v % 16 == i) == 16**3
assert max(p ** (-2), (1 + 2 * rho) / p) < D
for r in [2, 3]:
    assert (1 + 2 * rho) * p ** (-2 * r) < D**r
assert A * D**4 > 1
for n, bits in [(128, 50), (256, 100)]:
    assert (A * D) ** n * (1 << (8 * bits)) < 1
    print("on a retained half", n, "words give", bits, "bits")
print("projected and ordinary short-grid estimates verified")
