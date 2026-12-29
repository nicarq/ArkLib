from functools import cache
from math import comb as C
from time import perf_counter

D = 128
W = 31
clock = perf_counter()


def progress(*msg):
    print(round(perf_counter() - clock, 2), *msg, flush=True)


@cache
def sign_moment(j, k):
    x, rem = divmod(sum(C(j, i) * (2 * i - j) ** k for i in range(j + 1)), 2**j)
    assert rem == 0
    return x


@cache
def deriv(k):
    assert k % 2 == 0 and k >= 2
    out = [0]
    for j in range(1, W + 1):
        x, rem = divmod(sign_moment(j, k), j)
        assert rem == 0
        out.append((-1) ** (j + 1) * x)
    return tuple(out)


@cache
def pair(k, t):
    if k > t:
        return pair(t, k)
    p, q = deriv(k), deriv(t)
    return tuple(sum(p[j] * q[i - j] for j in range(1, i)) for i in range(W + 1))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def contract(x, y):
    return [
        sum(x[i + j] * b for j, b in enumerate(y[: W - i + 1]) if b)
        for i in range(W + 1)
    ]


def add(x, y, b):
    for i, a in enumerate(y):
        x[i] += a * b


def radial(d):
    out = [[1] + [0] * d]
    for n in range(1, W + 1):
        v = []
        for k in range(d + 1):
            s = sum(
                (-1) ** (i + 1)
                * sign_moment(i, 2 * j)
                * C(k, j) ** 2
                * out[n - i][k - j]
                for i in range(1, n + 1)
                for j in range(k + 1)
            )
            z, r = divmod(s * D, n)
            assert r == 0
            v.append(z)
        out.append(v)
    return out


def gram(poly, den, F):
    d = len(poly) - 1
    L = [
        [
            sum(poly[k + j] * C(k + j, k) ** 2 * F[W - i][j] for j in range(d + 1 - k))
            for i in range(W + 1)
        ]
        for k in range(d + 1)
    ]
    progress("radial", 64 * L[0][0] / (den * C(D, W)))

    @cache
    def U(m, k):
        vec = [0] * (W + 1)
        for l in range(k - m + 1):
            r = k - m - l
            add(
                vec,
                pair(m + 2 * l + 2 - m % 2, m + 2 * r + 1 + (1 - m % 2)),
                C(k, l) * C(k, r),
            )
        return vec

    def Aco(n, k):
        x = [0] * (W + 1)
        for t in range(n, d + 1 - k):
            add(x, contract(L[k + t], U(n, t)), C(k + t, t) ** 2)
        return x

    @cache
    def Bco(s, k):
        x = [0] * (W + 1)
        for t in range(k + s, d + 1):
            add(x, contract(L[t], deriv(2 * (t - k) + 2)), C(t, k + s) * C(t, k - s))
        return x

    @cache
    def Bsum(s, k, a):
        return dot(Bco(s, k), pair(a + 1, 2 * k - a + 1))

    def B(m, n, sign):
        s = abs(m + sign * n) // 2
        val = 0
        for k in range((m + n) // 2, d - s + 1):
            for l in range(k - (m + n) // 2 + 1):
                a = m + 2 * l
                b = 2 * k - a
                val += (
                    Bsum(s, k, min(a, b))
                    * C(k + (m + sign * n) // 2, l + m)
                    * C(k - (m + sign * n) // 2, l)
                )
        return val

    T = [[0] * D for _ in range(D)]

    def add_coeff(m, n, w):
        m %= 2 * D
        n %= 2 * D
        T[m % D][n % D] += w * (-1) ** (m // D + n // D)

    for n in range(1, d, 2):
        As = [Aco(n, k) for k in range(1, d - n + 1)]
        for m in range(1, d - n + 1, 2):
            w = sum(dot(U(m, k), As[k - 1]) for k in range(m, d - n + 1))
            add_coeff(m, n, 2 * D**2 * w)
    progress("A")
    for m in range(1, 2 * d, 2):
        for n in range(1, min(2 * d - m, m) + 1, 2):
            w = B(m, n, 1) + B(m, n, -1)
            add_coeff(m, n, 4 * D * w)
            if m != n:
                add_coeff(n, m, 4 * D * w)
    progress("B")
    Cc = [
        D * (1 + (m != 0)) * sum(dot(L[k], U(m, k)) for k in range(m, d + 1))
        for m in range(0, d + 1, 2)
    ]

    def sign(x):
        return 0 if x % D else 1 - 2 * ((x // D) % 2)

    out = []
    for a in range(1, D // 2):
        diag = sum(v * sign(2 * i * a) for i, v in enumerate(Cc))
        row = []
        for b in range(1, D // 2):
            if (a & -a) != (b & -b):
                row.append(0)
                continue
            value = diag if a == b else 0
            for m in range(1, D, 2):
                for n in range(1, D, 2):
                    if T[m][n]:
                        value += T[m][n] * (sign(m * a + n * b) + sign(m * a - n * b))
            row.append(value)
        out.append(row)
    assert out == list(map(list, zip(*out)))
    scale = den * D * C(D - 2, W - 2)
    progress("done")
    for i in [j for j in [0, 1, 3, 7, 15, 31] if j < D // 2 - 1]:
        r = out[i]
        print(
            "lag",
            i + 1,
            "diag",
            64 * r[i] / scale,
            "Gershgorin upper",
            64 * sum(map(abs, r)) / scale,
        )
    return out, scale
