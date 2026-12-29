from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, gcd

from jointquad import G, power, root, spectrum
from law import exp
from lowerprofile import caps, levels, lg
from relax import amp, lower
from signtier import upper

assert __debug__
grades = {
    3: (17, 40, [(974, 31, 45), (1616, 31, 26), (2359, 31, 18), (3128, 31, 14)]),
    7: (19, 44, [(940, 31, 47), (1557, 32, 28), (2271, 32, 19), (3014, 31, 14)]),
    14: (21, 50, [(883, 31, 51), (1461, 32, 30), (2131, 32, 21), (2829, 32, 16)]),
    24: (25, 60, [(809, 32, 58), (1336, 33, 35), (1949, 32, 23), (2592, 32, 18)]),
    36: (28, 66, [(732, 32, 65), (1208, 33, 40), (1758, 33, 27), (2338, 32, 20)]),
    50: (31, 74, [(650, 32, 73), (1077, 34, 47), (1564, 33, 31), (2078, 33, 23)]),
    64: (34, 82, [(578, 33, 82), (964, 34, 53), (1396, 34, 36), (1850, 33, 26)]),
    76: (37, 90, [(522, 33, 89), (878, 35, 60), (1268, 34, 40), (1674, 34, 29)]),
    86: (39, 96, [(478, 33, 95), (813, 35, 64), (1173, 35, 44), (1541, 34, 31)]),
    94: (40, 98, [(445, 33, 100), (765, 35, 68), (1102, 35, 47), (1442, 34, 33)]),
    100: (41, 102, [(422, 33, 104), (731, 35, 71), (1052, 35, 49), (1371, 34, 35)]),
}


def transfer_check(b, x, level):
    base = 10**9
    at = ceil(base * exp(x * b, True))
    co = [0] + [ceil(base * (upper(d * x) + upper(-d * x)) / 2) for d in (1, 2)]

    @cache
    def trace(seq):
        p, q, r, s = ([1] + [0] * 31, [0] * 32, [0] * 32, [1] + [0] * 31)
        for h in seq:
            u = at if h == 1 else base
            m = co[h]
            for j in range(31, 0, -1):
                p[j], q[j] = p[j] + q[j], u * (base * p[j - 1] + m * q[j - 1])
                r[j], s[j] = r[j] + s[j], u * (base * r[j - 1] + m * s[j - 1])
            p[0] += q[0]
            r[0] += s[0]
            q[0] = s[0] = 0
        return [a + d for a, d in zip(p, s)]

    goal = exp(682 * x * b - level - 11, False)
    for lag in range(1, 128):
        if lag == 64:
            continue
        g = gcd(lag, 128)
        z = [1] + [0] * 31
        for j in range(g):
            h = trace(tuple(1 + ((j + i * lag) % 64 >= 16) for i in range(128 // g)))
            z = [sum(z[i] * h[k - i] for i in range(k + 1)) for k in range(32)]
        assert F(z[31], 2**98 * base**62) ** 11 < goal, (b, x, level)
    trace.cache_clear()


@cache
def sinecost(s, x):
    return F(ceil(10**20 / exp(x * s, False)), 10**20)


def four_cost(data, level):
    result = {}
    for j, (e, r, s) in enumerate(data):
        h = (1,) * (4 - j) + (2,) * j
        x = F(s, 100)
        p = F(r, 100)
        norm = (2**98 * p**31 * (1 - p) ** 97) ** 11
        y = 1
        for d in (1, 2, 2, 2):
            z = 0
            for ss in product((-1, 0, 1), repeat=4):
                n = sum(map(abs, ss))
                u = sum(k * i for k, i in zip(h, ss))
                z += (1 - p) ** (4 - n) * (p / 2) ** n * sinecost(d * u * u, x)
            y *= z
        assert y**88 * exp(level + 24 + x * e / 4, True) < norm
        result[h] = e
    assert 4 * 8 * 128**4 < exp(F(24), False)
    return result


def profile(V, m, beta):
    alpha = F(341, 4 * m)
    U = F("3.0625") * V
    H = F(".1875") * (V + 341**2) * (2 + root(F(2))) / F("1.75")

    def estimate(p):
        def f(n, up):
            t = beta * n

            def g(j):
                y = n * 2 + 2 * j * t
                if up:
                    return power(y // 1)
                return G ** ceil(y)

            return ((g(p) + g(-p)) / 2 - (G ** (n * 2) if up else power(n * 2))) / t**2

        A = (1 - alpha) * power(682) + alpha * power(682 - m)
        mu = (1 - alpha) * f(682, True) + alpha * f(682 - m, True)
        sd = (f(682 - m, True) - f(682, False)) / 2
        val = 112 * (128 * A * A + mu * U + 2 * root(U * H) * sd + f(682 - m, True) * H)
        return max(12 if p == 1 else 15, ceil(10 * val) / F(10))

    return estimate(1), estimate(2)


def four(V, m, b, D):
    n = 682 - m
    T = D[(1,) * 4]
    J = 4 * n - T
    alpha = F(341, 4 * m)
    B = 64 * (F("3.0625") * F("1.75") * V + F("3.415") * F(".1875") * (V + 341**2))
    a = F(T, 4)
    c2 = (
        F(24, 16)
        * B
        / (n - a)
        * 128
        * 112
        * ((1 - alpha) / (682 - a) + alpha / (n - a))
    )
    c4 = (
        F(16 * 168, 256)
        * (F(b, 100) * n / (n - a)) ** 2
        * B
        * 128
        * 112
        * ((1 - alpha) / (682 - a) ** 2 + alpha / (n - a) ** 2)
    )
    base = T + 4 * J // 5
    acc = 0
    for h in product(range(1, 7), repeat=4):
        if sum(h) > 9:
            continue
        k = lower(h, b)
        t = max(T, D.get(tuple(sorted(h)), 0) - k)
        assert k >= 0 and T >= 400 and J > 0
        u = max(F(1, 5), F(4 * n - t, J))

        def term(j, t=t, u=u):
            return max(power(base - T) * 5**j, power(t - T) / u**j)

        val = power(k) * (
            114**4 * power(base) + power(T) * min(c2 * term(2), c4 * term(4))
        )
        for i in h:
            val *= spectrum(1)[i]
        acc += val
    return ceil(acc)


def price(a):
    V, m = caps(a)
    b, t, data = grades[a]
    beta = F(b, 100)
    transfer_check(beta, F(t, 100), a)
    D = four_cost(data, a)
    p, q = profile(V, m, beta)
    s = four(V, m, b, D)
    v = ceil(2890 + 30 * (p - 12))
    f = ceil(26250000 + 441000 * (p - 12) + 11200 * q * root(q) + s)
    alpha = F(341, 4 * m)
    u = 120 * F("5.224") * (
        (1 - alpha) * power(682) + alpha * power(682 - m)
    ) + 114 * 28 * power(1364)
    M = 224 * 24 + 6 * (amp(2) * amp(1) * p + 114**2 * 79 * 28 * power(3780))
    M += amp(1, 0, 74) ** 3 * q * root(q) + 114**3 * 28**3 * power(2300)
    assert v < 4760
    w = min(4 * u * M, 4 * M * M / (6 * (4760 - v)))
    return V, m, p, q, v, f, ceil(f + w), float(u)


def check():
    assert 2 * 128 * 127 < exp(F(11), False)
    assert sum(spectrum(1)) < 28 and sum(spectrum(2)) < 79

    def one(n):
        return sum(y * power(464 * min(j * j, 54)) for j, y in enumerate(spectrum(n)))

    assert one(3) + 3 * F("21.25") * one(1) < 24
    for a, (k, v, f) in zip(levels, bounds, strict=True):
        z = price(a)
        assert z[4] <= v and z[6] <= f * 10**6
        y = F(k) / F("33.6")
        assert y > 11 and y - 11 - 11 * lg(y / 11) > a + lg(F(64 * 64))
        print(a, k, v, f, z[4], z[6], flush=True)


bounds = [
    (1179, 2890, 36),
    (1369, 2890, 41),
    (1680, 2929, 51),
    (2098, 3004, 83),
    (2577, 3112, 138),
    (3118, 3277, 251),
    (3646, 3493, 462),
    (4092, 3736, 797),
    (4460, 3982, 1219),
    (4752, 4186, 1663),
    (4970, 4366, 2113),
]


if __name__ == "__main__":
    check()
