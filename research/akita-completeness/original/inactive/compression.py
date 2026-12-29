from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import factorial as fac
from multiprocessing import Pool

from binary import C, D, coefficients, cosines, orders, q, root

assert __debug__


scale = 10**5
base = D**2 - 28 * D


@cache
def transform(m):
    U = []
    for p in range(m + 1):
        v = [0] * (2 * m + 1)
        for a in range(2 * p + 1):
            for b in range(2 * (m - p) + 1):
                v[a + b] += C(2 * p, a) * C(2 * (m - p), b) * (-1) ** b
        U.append([(i, w) for i, w in enumerate(v) if w])
    return U


def pairs(t, s, k, d=0):
    weights = {}
    for j in range(t + 1):
        x = j - s
        y = (x + 8) // 16
        a = y if d else x - 16 * y
        weights[a] = weights.get(a, 0) + C(t, j)
    c0, c1, c2, c3 = coefficients
    M = 2 * k

    def table(p):
        T = [[0] * (M + 1 - i) for i in range(M + 1)]
        for x, u in weights.items():
            for y, v in weights.items():
                A, B = p(x, y)
                powers = [u * v]
                for _ in range(M):
                    powers.append(powers[-1] * B)
                w = 1
                for i, row in enumerate(T):
                    for j in range(M + 1 - i):
                        row[j] += w * powers[j]
                    w *= A
        return T

    return table(lambda x, y: (c0 * x + c2 * y, c0 * x - c2 * y)), table(
        lambda x, y: (c1 * x + c3 * y, c3 * x - c1 * y)
    )


@cache
def entries(k, u):
    b = k + 1
    return [
        (
            a + b * (v + b * (r + b * (u - a - v - r))),
            C(u, a) * C(u - a, v) * C(u - a - v, r),
        )
        for a in range(u + 1)
        for v in range(u + 1 - a)
        for r in range(u + 1 - a - v)
    ]


def moment(t, s, k, d=0):
    E, F = pairs(t, s, k, d)
    b = k + 1
    L = [0] * (b**4)
    for m in range(k + 1):
        for n in range(k + 1 - m):
            U = [
                [E[2 * m - i][2 * n - j] * F[i][j] for i in range(2 * m + 1)]
                for j in range(2 * n + 1)
            ]
            den = base ** (m + n) << (4 * t)
            for a, f in enumerate(transform(m)):
                v = [sum(w * row[i] for i, w in f) for row in U]
                for c, g in enumerate(transform(n)):
                    num = sum(w * v[j] for j, w in g)
                    assert num >= 0
                    mlt = C(m + n, m) * C(m, a) * C(n, c)
                    L[a + b * ((m - a) + b * (c + b * (n - c)))] = (
                        num * scale * mlt + den - 1
                    ) // den
    assert L[0] == scale
    return L


def square(k, L, pair=False):
    out = [0] * len(L)
    for i in range(k // 2 + 1):
        for j in [i] if pair else range(i, k + 1 - i):
            m = 1 if pair else (1 + (i != j)) * C(i + j, i)
            V = [(r, L[r]) for r, _ in entries(k, j)]
            for a, _ in entries(k, i):
                u = L[a] * m
                for b, v in V:
                    out[a + b] += u * v
    return out


def row(t, s, k, d=0):
    L = moment(t, s, k, d)
    L = square(k, square(k, L))
    J = square(k, L, True)
    assert L[0] == scale**4 and J[0] == scale**8
    out = []
    for m in range(2, k + 1, 2):
        a = b = 0
        for x, mlt in entries(k, m):
            v = fac(m) // mlt
            a += v * L[x]
            b += v * J[x]
        out.append((a * scale**4, b))
    return out


def choose(n, k):
    return C(n, k) if 0 <= k <= n else 0


def pieces():
    r, k, n = 2**98, 31, 128
    forced = []
    while r:
        while C(n, k) > r:
            n -= 1
        if n < 100:
            break
        yield n, k, tuple(forced)
        r -= C(n, k)
        forced.append(n)
        k -= 1


cylinders = list(pieces())
left = 2**98 - sum(C(n, k) for n, k, f in cylinders)
assert 0 <= left and left * 10**7 < 2**98


@cache
def sign_bias(t, s):
    return max(
        abs(
            Q(
                sum(
                    (-1) ** i * choose(s, i) * choose(t - s, m - i)
                    for i in range(m + 1)
                ),
                C(t, m),
            )
        )
        for m in (2, 4)
    )


def graph(x, delta, width, n, forced):
    active = {(x - u) % 128 for u in range(128 - width, 128)}

    def color(u):
        if u >= n:
            return (0, 0) if u in forced else None
        return (1, 0) if u in active else (0, 1)

    def edge(u):
        p = color(u)
        r = color((u + delta) % 128)
        if p is None or r is None:
            return None
        return (p[0] + r[0], p[1] + r[1])

    E = {u: edge(u) for u in active if edge(u) is not None}
    M = Counter(E.values())
    J = Counter()
    for (a, b), count in M.items():
        for (c, d), cnt in M.items():
            J[a + c, b + d] += count * (cnt - ((a, b) == (c, d)))
    for u, (a, b) in E.items():
        v = (u + delta) % 128
        if v in E:
            c, d = E[v]
            i, j = color(v)
            J[a + c, b + d] -= 2
            J[a + c - i, b + d - j] += 2
    assert sum(J.values()) == len(E) * (len(E) - 1) and min(J.values()) >= 0
    return (
        len(active.intersection(range(n))),
        len(active.intersection(forced)),
        tuple(M.items()),
        tuple(J.items()),
    )


@cache
def counts(n, k, structure):
    X, f, M, J = structure
    Y = n - X

    def assignments(t, a, b):
        if a > X or b > Y:
            return 0
        return choose(X - a, t - f - a) * choose(Y - b, k - t + f - b)

    def weight(t, P):
        return sum(assignments(t, a, b) * v for (a, b), v in P)

    out = []
    for t in range(15, 32):
        W = assignments(t, 0, 0)
        if W:
            out.append((t, W, weight(t, M), weight(t, J)))
    assert sum(w for t, w, r, u in out) == C(n, k)
    return tuple(out)


def trials(width, x, delta):
    partial = {}
    for n, k, forced in cylinders:
        for t, w, u, v in counts(n, k, graph(x, delta, width, n, forced)):
            a, b, c = partial.get(t, (0, 0, 0))
            partial[t] = (a + w, b + u, c + v)
    assert sum(v[0] for v in partial.values()) + left == 2**98
    return partial


R = 10**6


@cache
def spectral(t, s, w, u, v):
    e = sign_bias(t, s)
    h = Q(u + e * v, w * t * t)
    first = root(h.numerator * R * R, h.denominator, 2)
    second = ((u + v) * R + w * t * t - 1) // (w * t * t)
    return min(R, max(first, second))


@cache
def rates(width, i):
    N = Counter()
    for h in range(8):
        for g in range(8):
            if g == h:
                continue
            for t, (w, u, v) in trials(width, 8 * i + h, g - h).items():
                for s in range(t + 1):
                    level = spectral(t, s, w, u, v)
                    a = w * C(t, s) * 2 ** (31 - t)
                    N[t, s, 0] += a * (R + 7 * level)
                    N[t, s, 1] += a * 7 * (R - level)
    den = 56 * 2 ** (31 + 98) * 8 * R
    assert sum(N.values()) * 2**98 == den * (2**98 - left)
    return N, den


vprice = Q(1, 2**1136) + Q(2**32, q) ** 256 * (
    Q(q**128, 2**7424) + Q(2 * q**64, 2**3712)
)
density = Q(2**32, q) ** 128
assert vprice < Q(1, 2**1135)


def computed(data, k, width):
    worst = max(
        Q(sum(C(t, s) * V[s][k // 2 - 1][0] for s in range(t + 1)), 1 << t)
        for t, V in data.items()
        if width == 112 or t == 31
    )

    def point(i):
        N, den = rates(width, i)
        u = (
            Q(
                sum(
                    value * data[t][s][k // 2 - 1][d] for (t, s, d), value in N.items()
                ),
                den,
            )
            + Q(left, 2**98) * worst
        )
        v = (
            u * (224 * 8) ** k * density / scale**8
            + vprice * fac(k) * (224 * 14336) ** k
        )
        return root(v.numerator, v.denominator, k)

    return list(map(point, range(16)))


def digit_rows(task):
    t, d = task
    if d:
        L = [row(t, s, max(orders), 1) for s in range((t + 1) // 2 + 1)]
        return t, [L[min(s, t + 1 - s)] for s in range(t + 1)]
    L = [row(t, s, max(orders)) for s in range(16)]
    return t, [L[s % 16] for s in range(t + 1)]


def report():
    from cellcaps import COMPRESSED

    cosines()
    with Pool(4) as workers:
        for d in range(2):
            data = dict(workers.imap(digit_rows, ((t, d) for t in range(15, 32))))
            for k in orders:
                values = [max(computed(data, k, width)) for width in (112, 128)]
                if k <= 16:
                    assert max(values) <= COMPRESSED[d][orders.index(k)]
                print(d, k, *values, flush=True)


if __name__ == "__main__":
    report()
