from fractions import Fraction as Q
from functools import cache
from math import comb as C
from math import factorial

assert __debug__
q = 2**32 - 99
rho = Q(2**32, q) ** 256
orders = tuple(range(4, 21, 2))


def cosines():
    low, high = Q(1414213562, 10**9), Q(1414213563, 10**9)
    assert low**2 < 2 < high**2
    intervals = ((2 + low, 2 + high), (Q(2), Q(2)), (2 - high, 2 - low))
    for a, (u, v) in zip(coefficients[1:], intervals):
        assert (a - 1) ** 2 <= u * D**2 / 4 <= v * D**2 / 4 <= (a + 1) ** 2


def root(n, d, k):
    lo, hi = -1, 1
    while hi**k * d < n:
        hi *= 2
    while lo + 1 < hi:
        m = (lo + hi) // 2
        if m**k * d >= n:
            hi = m
        else:
            lo = m
    return hi


def put(T, key, m, y):
    if y:
        a = T.setdefault(key, [0] * len(m))
        for i, v in enumerate(m):
            a[i] += v * y


@cache
def coeff(x, k):
    return [[C(i, j) * x ** (i - j) for j in range(i + 1)] for i in range(k + 1)]


D = 10**6
coefficients = [D // 2, 923880, 707107, 382683]
epsilon = 7 * D


def transforms(k):
    P = [0] * (k + 1)
    for a in range(k + 1):
        for i in range(a + 1):
            for j in range(k - a + 1):
                P[i + j] += (
                    C(a, i)
                    * C(k - a, j)
                    * epsilon ** (a - i)
                    * (D * D + epsilon) ** (k - a - j)
                    * (-1) ** j
                )
    return P


def combine(u, v):
    return {
        (i, j): sum(
            C(i, a) * C(j, b) * u[i - a, j - b] * v[a, b]
            for a in range(i + 1)
            for b in range(j + 1)
        )
        for i, j in u
    }


def table(t, s, d, k):
    letters = []
    for j in range(t + 1):
        z = j - s
        y = (z + 8) // 16
        letters.append((y if d else z - 16 * y, C(t, j)))
    V = [sum(c * x**j for x, c in letters) for j in range(2 * k + 1)]

    def raw(a, w):
        return {
            (i, j): a**i * w**j * V[i + 2 * j]
            for j in range(k + 1)
            for i in range(2 * (k - j) + 1)
        }

    u = raw(coefficients[0], 1)
    for z in coefficients[1:]:
        u = combine(u, raw(z, 2))
    v = {(i, j): u[2 * i, j] for i in range(k + 1) for j in range(k + 1 - i)}
    for _ in range(2):
        v = combine(v, v)
    assert v[0, 0] == 1 << (16 * t)
    return v


def costs(d=0, k=10, res=100, ks=(8, 10)):
    P = {m: transforms(m) for m in ks}
    M = {m: {} for m in ks}
    for t in range(17):
        for s in range(t + 1):
            v = table(t, s, d, k)
            for m in ks:
                num = sum(p * v[i, m - i] for i, p in enumerate(P[m]))
                den = D ** (2 * m) << (16 * t)
                M[m][t, s] = root(num * res**m, den, m) if num else 0
    return M


def majorant(T):
    R = T.copy()
    for t in range(16):
        for s in range(t + 1):
            R[t + 1, s + (2 * s >= t)] += max(
                0, 2 * R[t, s] - R[t + 1, s] - R[t + 1, s + 1]
            )
    assert all(R[p] >= T[p] for p in T)
    assert all(2 * R[t, s] <= R[t + 1, s] + R[t + 1, s + 1] for t, s in T if t < 16)
    return R


@cache
def colex():
    n, k, L = 128, 31, 2**98
    a = [0] * 24
    while L:
        while C(n, k) > L:
            n -= 1
        if n < 23:
            break
        for z in range(24):
            if z <= k:
                a[z] += C(n - 23, k - z)
        L -= C(n, k)
        k -= 1
    assert sum(C(23, z) * v for z, v in enumerate(a)) + L == 2**98
    return a, L


def windows(T, k):
    M = {}
    for a in range(17):
        for b in range(17 - a):
            M[a, b, 0, 0, a + b] = [C(16, a) * C(16 - a, b) * (1 << (16 - a - b))] + [
                0
            ] * k
    D = 1 << 16
    W, L = colex()
    for h in range(8):
        U = {}
        for (a, b, c, d, z), v in M.items():
            x = T[a + b + c + d, b + d]
            cf = coeff(x, k)
            g = [sum(f * w for f, w in zip(row, v)) for row in cf]
            if h == 7:
                put(U, (0,), g, W[z])
                continue
            for i, j, r in [(1, 0, a), (0, 1, b), (0, 0, 16 - h - a - b)]:
                if r:
                    put(U, (a - i, b - j, c, d, z), g, 2 * r)
                    put(U, (a - i, b - j, c + 1, d, z + 1), g, r)
                    put(U, (a - i, b - j, c, d + 1, z + 1), g, r)
        if h < 7:
            D *= 2 * (16 - h)
        M = U
    m = M[0,]
    assert m[0] == D * (2**98 - L)
    return [Q(v + D * L * (8 * max(T.values())) ** j, D << 98) for j, v in enumerate(m)]


def bound(T, k, res):
    M = windows(majorant(T), k)
    H = rho * M[k] / res**k + Q(14336**k, 2**1136)
    return root(H.numerator * factorial(k) * 224**k, H.denominator, k)


if __name__ == "__main__":
    from cellcaps import BINARY

    cosines()
    for d in (0, 1):
        for k, T in costs(d, max(orders), 100, orders).items():
            v = bound(T, k, 100)
            if k <= 16:
                assert v <= BINARY[d][orders.index(k)]
            print(d, k, v, flush=True)
