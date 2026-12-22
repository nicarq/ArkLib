from fractions import Fraction as F
from math import factorial
from coefficients import pi_bounds, roots, floor
from comparison import array


def table(Q, m):
    p, q = pi_bounds(Q**2)
    assert q - p < F(1, 10 * Q)
    t = p / m

    def approx(h):
        s = sum((-1) ** i * t ** (2 * i + h) / factorial(2 * i + h) for i in range(7))
        assert t ** (14 + h) / factorial(14 + h) < F(1, 10 * Q)
        return round(s * Q)

    u, v = approx(0), approx(1)

    def seq(d):
        w = [Q, u] if d == 0 else [0, v]
        for i in range(2, 2 * m):
            w.append((2 * u * w[-1]) // Q - w[-2])
        return w

    return seq(0), seq(1)


def main():
    R, p = array()
    k, l = 701, 1049
    m = k + l
    Q = 10**26
    C, S = table(Q, m)
    z0 = 2 * p - 1
    z = round(Q * z0)
    s = floor(Q * roots(1 - z0 * z0, Q)[0])
    c = [3 * (l - 1) ** 2 + (2 * i - l + 1) ** 2 for i in range(l)]
    norm = sum(x * x for x in c)
    total = 0
    for j in range(2 * m):
        re = im = 0
        for i, x in enumerate(c):
            h = i * j % (2 * m)
            re += x * C[h]
            im += x * S[h]
        F0 = max(0, z * (C[j] - Q) - s * S[j])
        total += (-1) ** (j + 1) * (re**2 + im**2) * F0
    E = F(4 * (2 * m) ** 2, Q)
    assert E < F(1, 100)
    loss = R * (F(total, Q**4 * norm * 2 * m) - 25 * l * E)
    print("k,l,m,Q, fixed sum, norm, lower bound ppb")
    print(k, l, m, Q, total, norm, float(loss * 10**9), floor(loss * 10**9))
    assert loss * 10**9 > 100309


if __name__ == "__main__":
    main()
