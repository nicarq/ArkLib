from collections import Counter
from math import comb, factorial

from actual import BB, CYL, MASS, SS, P, Q, ceil, d, factors, masses, poly, upper, y


def conv(a, b):
    return tuple((u + t, m * n) for u, m in a for t, n in b)


def compress(a):
    c = Counter()
    for u, n in a:
        c[u] += n
    return tuple(c.items())


BBBB = compress(conv(BB, BB))


def root(a, r):
    assert a >= 0
    v = ceil(a * P**r)
    i, j = -1, 2 * P
    while j - i > 1:
        k = (i + j) // 2
        if k**r >= v:
            j = k
        else:
            i = k
    assert j**r >= v
    return Q(j, P)


def powers(f):
    return [[]] + [masses([a**j for a in f], 2**j) for j in range(1, 5)]


ds, ys = map(powers, (d, y))


def weights(n, k, m, r):
    q = r + r % 2
    E = factors(m, n, k, 2 * r)
    A, B = (SS, BB) if q == 2 else (BB, BBBB)
    w = [[Q(1)] for j in range(r)]
    for h in range(1, 65):
        a, b = poly(E, A, h), poly(E, B, h)
        for j in range(r):
            w[j].append(
                root(
                    max(a**z * b ** max(0, n - z - 32 * j) for z in (n - 96, 32)),
                    2 * r * q,
                )
            )
    return w


def multiply(a, b):
    return [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(5)]


def bound(F, W):
    r = len(W)
    H = []
    for j, row in enumerate(W, 1):
        v = [
            sum((a * b for a, b in zip(f, row)), Q(0)) / factorial(i)
            for i, f in enumerate(F)
        ]
        z = v
        for _ in range(1, j):
            z = multiply(z, v)
        H.append([comb(4, j) * a for a in z])
    R = [[Q(0)] * 5 for _ in range(1 + r)]
    R[0][0] = Q(1)
    for a in [1, 2, 2, 2] * 8:
        for j in range(r, 0, -1):
            for u in range(1, j + 1):
                t = multiply(R[j - u], [b * a**k for k, b in enumerate(H[u - 1])])
                R[j] = [upper(c + d) for c, d in zip(R[j], t)]
    return 24 * R[r][4]


def fourth(m):
    tail = Q(sum(c[3] for c in CYL[6:]), MASS)
    stats = [tail * (224 * sum(F[1])) ** 4 for F in (ds, ys)]
    for n, k, _, mass in CYL[:6]:
        for r in range(1, 5):
            W = weights(n, k, m, r)
            for i, F in enumerate((ds, ys)):
                stats[i] += Q(mass, MASS) * bound(F, W)
    return [
        ceil(upper(v * Q(100001, 100000), 2)) + [49, 0][i] for i, v in enumerate(stats)
    ]


assert 21 * 112 < 49**2
for m in (1, 2, 4, 6, 8, 10, 12, 14):
    g = fourth(m)
    assert (
        g
        == {
            1: [2041, 6715],
            2: [867, 4328],
            4: [613, 2572],
            6: [603, 1804],
            8: [602, 1374],
            10: [601, 1107],
            12: [601, 931],
            14: [601, 812],
        }[m]
    )
    print(m, g, float(Q((2 * sum(g) + 264) ** 4 * 5, 10**16)), flush=True)
assert 5 * 3328**4 * 1000 < 62 * 10**16
