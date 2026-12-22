from math import comb
from fractions import Fraction as F
from lift import S, cos_bound


def e(r, j):
    a = (121 - r - j) * 1000
    b = -1000 * r
    c = -924 * j
    n = 121
    S = [0, 0, 1]
    p = 1000
    q = -924
    for k in range(31):
        D0 = a + b + c
        D1 = a * (-p + q) + b * (p + q)
        D2 = -(p * p) * q * n
        N = (
            (D0 - k * q) * S[-1]
            + (D1 + (k - 1) * p * p) * S[-2]
            + (D2 + (k - 2) * p * p * q) * S[-3]
        )
        assert N % (k + 1) == 0
        S.append(N // (k + 1))
    return S[2:]


def direct(r, j):
    poly = [1] + [0] * 31
    for x in [1000] * (121 - r - j) + [-1000] * r + [-924] * j:
        poly = [1] + [poly[i] + x * poly[i - 1] for i in range(1, 32)]
    return poly


def perms():
    for f in (1000, -924, -1000):
        for a in range(5):
            for b in range(5 - a):
                for g in (1000, -924, -1000):
                    z = [f] + [-1000] * a + [-924] * b + [1000] * (4 - a - b)
                    poly = [1] + [0] * 5
                    for x in z:
                        poly = [1] + [poly[i] + x * poly[i - 1] for i in range(1, 6)]
                    poly[1] += g
                    for u in set(z[1:]):
                        p = poly[:]
                        p[2] += g * (f + u)
                        yield a + (f == -1000) + (g == -1000), p


def calc():
    assert all(1000 * cos_bound(32 * j)[0] >= -924 * S for j in range(16) if j != 8)
    B = 2**98
    T = B - comb(126, 31) - comb(122, 30) - comb(121, 29)
    den = B * 1000**31
    rows = [0] * 129
    ps = list(perms())
    for r in range(122):
        for j in range(122 - r):
            p = e(r, j)
            if j in [0, 121 - r] or r % 13 == 0 and j % 7 == 0:
                assert p == direct(r, j)
            terms = p[31:25:-1]
            for t, coeff in ps:
                v = sum(x * y for x, y in zip(coeff, terms))
                rows[r + t] = max(rows[r + t], T * 1000**31 - v)
    rows[128] = den
    for i in range(1, 129):
        rows[i] = max(rows[i], rows[i - 1])
    return [F(v, den) for v in rows]


if __name__ == "__main__":
    from math import ceil

    R = calc()
    for i in range(129):
        if i % 8 == 0 or i >= 118:
            print(i, ceil(R[i] * 10**6), ceil(7168 * (1 + R[i])))
