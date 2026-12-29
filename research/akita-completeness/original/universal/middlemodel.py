from math import comb, isqrt

from orderprice import counts

K = 256
R = 48
assert __debug__ and K == 2**8
U = 692**2 * 21200
D = 1970 * 10**6
L = 10**11
RATE = 2085
raw = counts(2, 28673)
assert sum(raw) == 2**1024


def root(i):
    v = 1 << (R * K + i)
    f = v
    for _ in range(8):
        f = isqrt(f)
    assert f**K <= v < (f + 1) ** K
    return f


base = list(map(root, range(K)))


def moments(w):
    M = [0] * 5
    for energy, c in enumerate(raw):
        x = w * max(0, energy - 9568) ** 2
        i, r = divmod(x * RATE * K // L, K)
        p = (base[r] * c) << i
        for j in range(5):
            M[j] += p
            p *= x
    return M


def mul(a, b):
    return [sum(comb(i, k) * a[k] * b[i - k] for k in range(i + 1)) for i in range(5)]


def power(a, n):
    if n == 1:
        return a
    q = power(a, n // 2)
    z = mul(q, q)
    return z if not n % 2 else mul(a, z)


s = mul(power(moments(60), 240), power(moments(25), 272))
z = mul(s, [(-U) ** i for i in range(5)])
p = 4 * (
    L * L * (D * z[1] - z[2])
    + 2 * L * 59 * (D * z[2] - z[3])
    + 59**2 * (D * z[3] - z[4])
)
e = (RATE * (U + D) + L - 1) // L
q = (D * (L + 59 * D)) ** 2 << (512 * (1024 + R) + e)
assert p << 132 > q
print("lower at 692", e)


def upper(w):
    v = 0
    for energy, c in enumerate(raw):
        x = w * max(0, energy - 9632) ** 2
        i, r = divmod(-(-x * 2700 * K // L), K)
        v += (c * (base[r] + 1)) << i
    return v


total = upper(60) ** 240 * upper(25) ** 272
for u in (1013, 1092, 1168):
    shift = (u * u * 21200 * 2700) // L + (1024 + R) * 512
    bits = shift - total.bit_length()
    assert total < 1 << (shift - bits)
    assert bits >= {1013: 416, 1092: 511, 1168: 609}[u]
    print("upper", u, bits)
