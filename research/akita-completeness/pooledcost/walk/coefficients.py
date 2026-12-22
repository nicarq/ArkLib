from fractions import Fraction as F
from math import isqrt
from degree import a, b, S, g, gamma, loss


def floor(x):
    return x.numerator // x.denominator


def roots(x, T):
    y = isqrt(floor(x * T * T))
    return F(y, T), F(y + 1, T)


def atan(t, T):
    assert 0 <= t <= F(1, 2)
    z = F(0)
    power = t
    k = 1
    while True:
        prev = z
        z += power / k
        if abs(power) * T < k:
            return min(prev, z), max(prev, z)
        power *= -(t * t)
        k += 2


def pi_bounds(T):
    a0, a1 = atan(F(1, 5), T)
    b0, b1 = atan(F(1, 239), T)
    return 16 * a0 - 4 * b1, 16 * a1 - 4 * b0


def phi_bounds(z, p, q, T):
    t0, t1 = roots((1 - abs(z)) / (1 + abs(z)), T)
    l = roots(1 + t0 * t0, T)[0]
    h = roots(1 + t1 * t1, T)[1]
    y = 4 * atan(F(floor(T * t0 / (1 + h)), T), T)[0]
    x = 4 * atan(F(floor(T * t1 / (1 + l)) + 1, T), T)[1]
    if z < 0:
        return p - x, q - y
    return y, x


def mul(x, y):
    vals = [a * b for a in x for b in y]
    return min(vals), max(vals)


def scale(x, c):
    return mul(x, (c, c))


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def construct(V, n):
    assert n >= 1024
    C = S - a * V
    U = b * V
    if U >= C or U == 0:
        return [F(0)] * (n + 1) if U else [C / 2, C / 2] + [F(0)] * (n - 1)
    z = 2 * U / C - 1
    T = 10**36
    step = 10 ** (len(str(n)) * 3 + 1)
    while True:
        p, q = pi_bounds(T)
        sl, sh = roots(1 - z * z, T)
        w = phi_bounds(z, p, q, T)
        sn = (sl, sh)
        rate = (F(C, q), F(C, p))
        term0 = scale(mul(rate, add(sn, scale(w, -z))), F(1, 2))
        term1 = scale(mul(rate, add(w, scale(sn, -z))), F(1, 2))
        offset = mul(
            rate,
            add(
                (F(1, 2 * n * (n + 1)) + F(1, n * (n + 2)),) * 2,
                scale(sn, F(178, 1000 * n)),
            ),
        )
        intervals = [add(term0, offset), term1]
        u, v = T, round(z * T)
        x, y = 0, floor(sl * T)
        znum = z.numerator
        zden = z.denominator
        for j in range(2, n + 1):
            u, v = v, (2 * znum * v + zden // 2) // zden - u
            x, y = y, (2 * znum * y + zden // 2) // zden - x
            err = j * j
            cp = (F(v - err, T), F(v + err, T))
            sp = (F(y - err, T), F(y + err, T))
            intervals.append(
                scale(
                    mul(rate, add(scale(sp, z / j), scale(mul(cp, sn), -1))),
                    F(1, j * j - 1),
                )
            )
        c = [F(round(h * step), step) for _, h in intervals]
        eps = max(max(abs(y - l), abs(y - h)) for y, (l, h) in zip(c, intervals))
        if eps * (n + 1) * n * n <= 1:
            break
        T *= 10**6
    c[0] += F(1, n * n)
    return c


def value(c, x):
    p = F(1)
    q = x
    y = c[0]
    for v in c[1:]:
        y += v * q
        p, q = q, 2 * x * q - p
    return y


def test():
    from itertools import product
    from math import ceil

    for V, n in [
        (7726610880, 1377),
        (509958579976, 1377),
        (425600000000, 2048),
        (840000000000, 1377),
    ]:
        C = S - a * V
        U = b * V
        c = construct(V, n)
        assert len(c) == n + 1
        measured = []
        for t in [F(i, 20) for i in range(21)] + [
            F(round(U / C * 10000) + i, 10000) for i in range(-3, 4)
        ]:
            if 0 <= t <= 1:
                e = 5 * gamma / g * (value(c, 2 * t - 1) - max(C * t - U, 0))
                assert 0 <= e <= loss(n)
                measured.append(e)
        print(
            "V",
            V,
            "degree",
            n,
            "largest error ppb on sample grid",
            ceil(max(measured) * 10**9),
        )
    w = [F(1, 5), F(4, 5)]
    z = [-1, F(2, 3)]
    for k in range(1, 10):
        c = [F(j * j - 3 * j + 1, 13) for j in range(k + 1)]
        exact = value(c, sum(a * b for a, b in zip(w, z)))
        got = F(0)
        for I in product(range(2), repeat=k):
            p, s, x = 1, 1, z[I[0]]
            acc = c[0] + c[1] * x
            for j in range(k):
                p *= w[I[j]]
                if j:
                    s, x = x, 2 * z[I[j]] * x - s
                    acc += x * c[j + 1]
            got += acc * p
        assert got == exact
    print("signed recurrence on two-atom laws verified through degree nine")


if __name__ == "__main__":
    test()
