assert __debug__
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt

p = 18837001
b = 631
base = 8**6
for l in (p, b):
    assert all(l % i for i in range(2, isqrt(l) + 1))
    assert pow(8, 30, l) == 1 and pow(8, 10, l) != 1 and pow(8, 6, l) != 1
    assert pow(base, 5, l) == 1
u = range(-127, 128)
d = {(a + h * base) % p: (a, h) for a, h in product(u, repeat=2)}
assert len(d) == 255**2
small = []
for c, e in product(u, repeat=2):
    z = -(c * base**2 + e * base**3) % p
    if z not in d:
        continue
    a, h = d[z]
    if max(a, h, c, e, 0) - min(a, h, c, e, 0) <= 127 and (a, h, c, e) != (0, 0, 0, 0):
        small.append(a + h * base + c * base**2 + e * base**3)
assert len(small) == 50
assert all(x % b for x in small)


def roots(l):
    for t in range(l):
        x, y = 1, 0
        for _ in range(8):
            x, y = y, (x + t * y) % l
        if x == l - 1 and y == 0:
            yield t


alphabet = {0} | {x % b for x in small}
assert list(roots(b)) == [100, 165, 466, 531]
for t in roots(b):
    for x, y in product(alphabet, repeat=2):
        if not (x or y):
            continue
        a, h = x, y
        for _ in range(6):
            a, h = h, (a + t * h) % b
            if h not in alphabet:
                break
        else:
            raise AssertionError((x, y, t))

q = 2**32 - 99
assert (15 * 15 * 32 // 8) ** 8 < q**3
assert all(next(i for i in range(1, 128) if pow(l, i, 128) == 1) == 16 for l in (p, b))
assert p % 8 == 1 and 2 * 3000**2 < p
assert 1500**2 > 2 * 4096 * 200
assert all(
    pow(8, 6, l) != 1 and pow(8, 10, l) != 1 and pow(8, 30, l) == 1 for l in (p, b)
)


def cosine(n, b):
    t = (2 * n) % b
    x = F(314159 * min(t, b - t), 100000 * b)
    u = sum((-1) ** i * x ** (2 * i) / factorial(2 * i) for i in range(9))
    return F(int(u**32 * 10**12) + 1, 10**12)


def rate(n, b):
    c = F(392, 1000) + F(484, 1000) * cosine(n, b) + F(124, 1000) * cosine(2 * n, b)
    return F(int(c**32 * 10**12) + 1, 10**12)


for modulus in (631, 331, 151):
    assert (sum(rate(n, modulus) for n in range(modulus)) / modulus) ** 32 < F(
        1, 2**169
    )
assert 3600**2 < q and 1800**4 < q**2
for modulus, order, degree in [(331, 10, 32), (151, 5, 16), (73, 3, 16), (19, 6, 32)]:
    assert next(i for i in range(1, 128) if pow(modulus, i, 128) == 1) == degree
    assert next(i for i in range(1, 128) if pow(8, i, modulus) == 1) == order
assert 4096 * (F(3, 2**169) + 128 * F(1, 2**200)) + F(1, 2**677) + F(1, 2**201) < F(
    1, 2**155
)
assert 4096 * (F(1, 2**169) + 128 * F(1, 2**200)) + F(1, 2**677) < F(1, 2**156)
for j in range(512):
    phases = [
        (1024 * i + j + k - 15808) // 128 for i in range(24, 29) for k in (0, 512)
    ]
    assert (
        66 <= min(phases) <= max(phases) <= 108 and len({t % 11 for t in phases}) == 10
    )
    assert all(
        0 <= (1024 * i + j + k - 15808) // 128 < 60
        for i in range(16, 22)
        for k in (0, 512)
    )
    for r in range(16, 19):
        raw = [
            (1024 * i + j + k - 15808) // 128 for i in range(r, r + 4) for k in (0, 512)
        ]
        assert min(raw) >= 0 and max(raw) < 60
        assert raw == [raw[0] + 4 * k for k in range(8)]
print("At least eight F shifts for unequal native planes except below 2^-156.")

assert all(next(i for i in range(1, 16) if pow(q, i, h) == 1) == 4 for h in (5, 15))
