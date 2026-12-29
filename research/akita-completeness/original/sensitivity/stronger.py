from fractions import Fraction as F
from functools import cache
from math import ceil, comb


def raw_moments(xs, n):
    return [sum((F(x) ** j for x in xs), F(0)) / len(xs) for j in range(n + 1)]


def cumulant(m):
    c = [0]
    for n in range(1, len(m)):
        c.append(m[n] - sum(comb(n - 1, j - 1) * c[j] * m[n - j] for j in range(1, n)))
    return c


def moments(c):
    m = [1]
    for n in range(1, len(c)):
        m.append(sum(comb(n - 1, j - 1) * c[j] * m[n - j] for j in range(1, n + 1)))
    return m


def inverse(mat):
    n = len(mat)
    a = [
        [F(v) for v in row] + [F(i == j) for i in range(n)] for j, row in enumerate(mat)
    ]
    for i in range(n):
        q = a[i][i]
        assert q > 0
        a[i] = [v / q for v in a[i]]
        for j in range(n):
            if j == i:
                continue
            q = a[j][i]
            a[j] = [u - q * v for u, v in zip(a[j], a[i], strict=True)]
    return [row[n:] for row in a]


def prod(xs, x):
    return sum(v * x**j for j, v in enumerate(xs))


@cache
def setup(m, d, split):
    c = cumulant(raw_moments([F(x * x) - F(43, 2) for x in range(-8, 8)], 2 * d))
    h = 2 if split else 1
    joint = [v * 8 * m * h**j * ((32 + 96 * 2**j) // h) for j, v in enumerate(c)]
    u = moments(joint)
    G = [u[j : j + d + 1] for j in range(d + 1)]
    return inverse(G), u


def test(m, d, split, den):
    inv, u = setup(m, d, split)

    def polynomial(x):
        return [prod(row, x) for row in inv]

    lo = 0
    hi = 100000
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if prod(polynomial(mid), mid) >= den:
            hi = mid
        else:
            lo = mid
    x = hi
    H = polynomial(x)
    L = prod(H, x)
    assert L >= den
    H = [v / L for v in H]
    assert prod(H, x) == 1
    assert (
        sum(h * k * u[i + j] for i, h in enumerate(H) for j, k in enumerate(H)) == 1 / L
    )
    deriv = sum(i * h * x ** (i - 1) for i, h in enumerate(H) if i)
    assert deriv > 0
    a = 1 / (2 * deriv)
    t = x - a
    assert t > 0
    assert all(
        sum(comb(i, j) * H[i] * t ** (i - j) for i in range(j, d + 1)) >= 0
        for j in range(2, d + 1)
    )
    norm = prod(list(map(abs, H)), F(224 * 3088)) ** 2
    return x, a, 1 / L, norm


groups = [
    (9, 10, False),
    (6, 4, False),
    (2, 3, False),
    (6, 2, False),
    (8, 1, True),
    (68, 1, True),
]


def check(d, den, short):
    tests = [
        test(m, d if i < 5 else short, s, den) for i, (_, m, s) in enumerate(groups)
    ]
    A = sum(g[0] * t[1] for g, t in zip(groups, tests))
    upper = 208 * 4816 * 8 + sum(g[0] * t[0] for g, t in zip(groups, tests))
    w = tests[-1][1] / A
    norm = tests[-1][3] * w
    grid = F(1001, 1000) * sum(g[0] * t[1] * t[2] for g, t in zip(groups, tests)) / A
    D = F(1000421, 1000000)
    scale = max(
        F(1), 10 * D * 36 * norm / 30537415881180805870269, norm / (2**75 * F(3, 1000))
    )
    fee = F(140, 10**9) * (1 + scale) + F(1, 2**76) + 32 * D * norm / 2**97
    return upper, grid + fee, tests, scale, fee


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    upper, pay, tests, scale, fee = check(5, 260, 5)
    assert pay < F(3845, 10**6) and upper == 8595011 and scale == 1
    print(
        "thresholds",
        upper,
        upper + 92 * 8 * 14336,
        "mass in trillionths",
        ceil(10**12 * pay),
    )
    print("contacts", [x for x, a, c, norm in tests])
