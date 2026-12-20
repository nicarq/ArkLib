from fractions import Fraction as F
from math import comb

from raw_mates import mate

Q = 1 << 32
q = Q - 99
assert 2 * 1024 * (q - 1) < 2**43
p = 20
poly = [1]
for _ in range(p):
    new = [0] * (len(poly) + 7)
    for k, a in enumerate(poly):
        for j in range(8):
            new[k + j] += a
    poly = new
assert sum(poly) == 8**20 and len(poly) == 141
assert poly[70] == sum((-1) ** k * comb(20, k) * comb(89 - 8 * k, 19) for k in range(9))
z = F(31415, 160000)
assert z - z**3 / 6 > F(5, 26)
bound = F(poly[70], 8**20) + F(13, 20) ** 20
b = F(85006, 100000)
slope = F(30315, 10000)
assert bound < b**20 and q < slope**20
sup = F(Q, q) * slope * b**6 * (b**2 + F(2, 256)) + F(198, q)
print("central coefficient", poly[70])
print("rho twentieth moment", bound, "upper norm", b)
print("aligned norm upper bound", sup, float(sup))
assert (1 << (43 + 1280)) * sup**5120 < 1
print("mean arbitrary monomial pair bias below 2^-128")
for d in range(16):
    for eps in (0, 1):
        for carry in (0, 1):
            for carry2 in (0, 1):
                s = d + carry
                t = d + eps + carry2

                def lengths(a):
                    return [
                        sum((x + a) // 16 == k for x in range(16)) for k in range(3)
                    ]

                u, v = lengths(s), lengths(t)
                assert sum(abs(u[k] - v[k]) * abs(k - 1) for k in range(3)) <= 2
print("top carry gap verified")
for x in range(1024):
    assert mate(mate(x)) == x and mate(x) != x and mate(x) // 256 == x // 256
for shift in range(1024):
    color = {}
    for i in range(1024):
        if i in color:
            continue
        color[i] = 0
        todo = [i]
        while todo:
            j = todo.pop()
            for k in (mate(j), (mate((j + shift) % 1024) - shift) % 1024):
                if k not in color:
                    color[k] = 1 - color[j]
                    todo.append(k)
                assert color[j] != color[k]
    assert sum(color.values()) == 512
print("all 1024 shifted pair graphs split into two independent classes")
