from fractions import Fraction as F
from math import isqrt

assert __debug__
q = 2**32 - 99
n = 1024
assert q**2048 > 2**65535
assert pow(q, n, 4096) == 1 and pow(q, n // 2, 4096) != 1


def sine(z):
    return z * (1 - z**2 / 6 + z**4 / 120)


def autocorrelation():
    m = 65536
    scale = 10**8
    height = []
    for j in range(m // 2):
        x = F(2 * j + 1, 2 * m)
        z = F(333, 106) * x
        w = F(355, 113) * min(16 * x % 1, 1 - 16 * x % 1)
        h = sine(w) / (16 * (sine(z) - z**7 / 5040)) + F(24, m)
        height.append(1 + isqrt(int((h**2 + F(1, 3000)) * scale**2)))
    height += height[::-1]
    peak = [max(height[i], height[(i + 1) % m]) for i in range(m)]
    assert m * max(peak) ** 2 < 2**80

    def encode(v):
        return int.from_bytes(b"".join(x.to_bytes(10, "little") for x in v), "little")

    conv = (encode(height[::-1]) * encode(peak * 2)).to_bytes(30 * m, "little")
    r = [
        int.from_bytes(conv[10 * i : 10 * (i + 1)], "little")
        for i in range(m - 1, 2 * m - 1)
    ]
    for j in (0, 1, 17, m // 2, m - 1):
        assert r[j] == sum(a * peak[(i + j) % m] for i, a in enumerate(height))

    def transfer(r):

        state = [max(r[i : i + 4096]) for i in range(0, m, 4096)]
        state = [state[i % 16] * max(r[i * 256 : i * 256 + 256]) for i in range(256)]
        state = [state[i % 256] * max(r[i * 16 : i * 16 + 16]) for i in range(4096)]
        for _ in range(5):
            state = [
                sum(r[16 * i + j] * state[(16 * i + j) % 4096] for j in range(16))
                for i in range(4096)
            ]
        return F(sum(state), q)

    factor = F(q // m + 1, q * scale**2) ** 8
    a0 = transfer(r) * factor
    a2 = transfer([x * x for x in r]) * factor**2
    a1 = F(sum(height) * (q // m + 1), q * scale)
    result = q**2 * (eta**2 * a0 + 2 * eta * delta * a1**8 + delta**2)
    squared = q**3 * (
        F(11, 10) * eta**4 * a2 + 11 * (2 * eta * delta * a1**8 + delta**2) ** 2
    )
    print(float(result), float(squared))
    assert squared < 2**10
    return result


eta = F(2**32, q)
delta = F(99, q)
order = 3000
degree = order * 15 // 2
assert order % 2 == 0 and 2 * (2 * degree) ** 2 < q
assert autocorrelation() < 2**20
assert 2**32 * (eta * (F(1, 16) + F(1, order)) ** 4 + delta) ** 2 < F(107, 100)
assert F(107, 100) ** 10 < 2
assert 11 * n + 32 * (1 - n) + 1 <= -21470
assert n + 1 < 2**11
assert 2 * 30**2 < q
c = F(sum((16 - abs(i)) ** 2 for i in range(-15, 16)), 16**4)
assert (q * eta**4 * c**8) ** 1000 * 2**4657 < 1
assert 4657 * n // 1000 >= 4768
assert 4768 - 2 >= 4096 + 2 * 335
print("two visible halves on one band, variation below 2^-335")

for bands, start in ((2, 300), (3, 420), (4, 550), (5, 690)):
    assert 32 * (1 - start) + 205 + 2 + 11 <= -4096 * bands - 800
    assert 31 * (1024 - 128 * bands) >= 840
    print(bands, start)
