from math import comb, gcd


def grid(n):
    z = [1]
    for w in [1] * 32 + [2] * 96:
        a = [sum((w * d * d) ** i for d in range(-8, 8)) for i in range(n + 1)]
        z = [
            sum(comb(i, j) * x * a[i - j] for j, x in enumerate(z[: i + 1]))
            for i in range(n + 1)
        ]
    return z


def simplify(a):
    d = gcd(*a)
    return [x // d for x in a]


def ortho(n):
    v = grid(2 * n + 1)
    c = [[1]]

    def inner(a, b, t=0):
        return sum(
            x * y * v[i + j + t] for i, x in enumerate(a) for j, y in enumerate(b)
        )

    for _ in range(n):
        k = c[-1]
        p = [0] + k
        for u in c:
            l = inner(u, u)
            t = inner(p, u)
            p = simplify(
                [x * l - y * t for x, y in zip(p, u + [0] * (len(p) - len(u)))]
            )
        assert all(not inner(p, u) for u in c)
        assert p[-1] > 0
        c.append(p)
    return [(p, inner(p, p)) for p in c]


def shift(p, a):
    return [
        sum(p[j] * comb(j, i) * a ** (j - i) for j in range(i, len(p)))
        for i in range(len(p))
    ]
