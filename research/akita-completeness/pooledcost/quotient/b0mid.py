from lift import coefficients, upward, F, S, RHO, comb, eligible, best
from functools import lru_cache
from math import ceil


@lru_cache(None)
def conditional(h, d):
    a, D = coefficients(h, d)
    b = [upward(F(sum(x * u**t for x, u in zip(a, D)), S**t)) for t in range(16)]

    def cost(m):
        return upward(
            F(sum(comb(m, t) * b[t] ** d for t in range(m + 1)), 2**m * S ** (d - 1))
        )

    return [cost(j // 2) for j in range(32)]


@lru_cache(None)
def mean(h, n):
    excluded = 128 - 15 * n if h != 4 else 128 - 16 * n + 7
    mass = eligible(excluded)

    def price(d):
        v = conditional(h, d)
        return RHO * sum(v[j] * m for j, m in mass.items()) / (2**98 * S)

    return min([F(1)] + [price(d) for d in range(1, 4 if h == 4 else 12)])


def middle(n):
    if n < 3:
        return 0
    u = 4928 + 7168 * mean(1, n) + 1792 * mean(2, n) + 448 * mean(4, n)
    return 14336 - ceil(u + F(14336, 2**199))


if __name__ == "__main__":
    for n in range(1, 9):
        print(n, middle(n), [ceil(mean(h, n) * 10**6) for h in (1, 2, 4)])
