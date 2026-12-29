from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

assert __debug__
q = 2**32 - 99
eta = F(2**32, q)


def spaces(d):
    offsets = (0, 8, 16, 32, 64)
    for piv in combinations(range(5), d):
        sz = [
            (j, t) for j, p in enumerate(piv) for t in range(p + 1, 5) if t not in piv
        ]
        for v in product(range(2), repeat=len(sz)):
            b = [1 << offsets[p] for p in piv]
            for (j, t), u in zip(sz, v):
                b[j] += u << offsets[t]
            yield b


def rank(v):
    b = {}
    for w in v:
        while w:
            k = w.bit_length()
            if k not in b:
                b[k] = w
                break
            w ^= b[k]
    return len(b)


def prices(I):
    weights = [F(sum(comb(128 - t, j) for j in range(32)), 2**98) for t in range(129)]
    return [F(1)] + [
        sum(weights[rank(x << (43 - i) for i in I for x in b)] for b in spaces(d))
        for d in range(1, 6)
    ]


def run():
    for d in range(1, 6):
        assert sum(1 for b in spaces(d)) == prod(32 - 2**i for i in range(d)) // prod(
            2**d - 2**i for i in range(d)
        )
    assert (
        128 * 2048
        + 11 * (2048 * 2 + 256 * 2)
        + 32 * (2048 + 256)
        + 2 * 128 * 11
        + 32 * 256
        == 194 * 2048 + 256
    )
    assert 3 * 194 - 9 * 64 == 6 and 6 ^ 2 == 4
    assert 64 + 6 + 43 < 128
    v = F(1, 2**1136) + eta**256 * (F(q**128, 2**7424) + F(2 * q**64, 2**3712))
    second = eta**128 * sum(F(q ** (62 - u), 2 ** (32 * (63 - u))) for u in range(63))
    assert v + second < F(15, 10**9)
    I = set(range(44))
    J = {i for i in I if i % 4 != 3}
    p, z, h = prices(I), prices(J), prices(range(24))
    mask = 30 * p[2]
    main = sum(
        2 ** (6 * d + 2 * e) * min(p[d], z[e], h[m]) * F(1, 2 ** max(0, 6 - 3 * m))
        for d in range(2)
        for e in range(d, 6)
        for m in range(d, 6)
    )
    bad = F(0)
    for j in range(4):
        K = I - set(range(24 + j, 40, 4))
        t, u = prices(K), prices(K & J)
        bad += F(3, 8**4) * sum(
            2 ** (4 * d + 2 * e + 2 * s) * min(p[d], u[e], t[s])
            for d in range(2)
            for e in range(d, 6)
            for s in range(d, 6)
        )
    total = v + second + mask + 8 * eta**63 * F(15, 8 * 4**8) * (main + bad)
    print("v and second, mask, main factor, carry factor, total")
    print(*(float(a) for a in (v + second, mask, main, bad, total)))
    assert total < F(17, 10**6)


if __name__ == "__main__":
    run()
