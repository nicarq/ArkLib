from math import ceil, comb, factorial, log2

import law
from tail3 import Q, bigexp, p, q

from terminal import F, density

assert __debug__


def density5():
    donors = {}
    selected = []
    for j in range(256):
        k, i = min(((i - 1108) % 7, i) for i in range(1024 + j, 1780, 256) if i >= 1108)
        assert k <= 3
        selected.append(i)
        group = (i - 1108) // 7
        donors[group] = max(donors.get(group, 0), k)
    assert len(set(selected)) == 256
    load = sum(128 * F(1, 4 * 32 ** (5 - k)) for k in donors.values())
    assert load < F(".496")
    assert density ** (128 * 102) * 40 * bigexp(load) < 67 * Q


def spectral():
    c = F(1, 2**13)
    root = comb(16, 6) * 48
    m = law.rec((1,) * 32, 1, 13) * F(q - 1, q - 2) ** 6
    price = F(8, q) * (
        F(64, q - 2) / (c - F(1, 32**4))
        + F(root, q - 2)
        + 2 * comb(16, 6) * F(1, 32**64)
    )
    bounds = price + m + F(1, 2 ** (6 * 63)) + F(2, 32**60)
    print("regular bias", -log2(bounds))
    assert bounds < F(1, 2**229)
    return F(1, 2**229)


def group_masses(m, A):
    B = 2**20
    t = [1, F(1, 1000 * A)] + [F(560000, A * A)] * (m - 1)
    v = [1] + [0] * m
    for w in [1] * 8 + [2] * 24:
        v = [
            sum(comb(k, i) * v[k - i] * t[i] * w**i for i in range(k + 1))
            for k in range(m + 1)
        ]
    v = [x / F(56) ** i for i, x in enumerate(v)]
    for k in range(1, m, 2):
        v[k] = law.sqrt_up(v[k - 1] * v[k + 1])
    v[1] = min(v[1], F(750, A * 28))
    coef = [ceil(x * B**i) for i, x in enumerate(v)]
    out = [0] * (m + 1)
    for lim in range(m // 6 + 1):

        def cv(a, b):
            return [
                sum(comb(k, i) * a[i] * b[k - i] for i in range(k + 1))
                for k in range(m + 1)
            ]

        def powers(a, n):
            h = [[1] + [0] * m]
            for i in range(n):
                h.append(cv(h[-1], a))
            return h

        low = powers([B**i if i < lim else 0 for i in range(m + 1)], 10)
        high = powers([coef[i] if i > lim else 0 for i in range(m + 1)], 5)
        for k in range(6):
            for j in range(11):
                ties = 16 - j - k
                shift = lim * ties
                if shift > m:
                    continue
                a = cv(low[j], high[k])
                const = (
                    comb(16, k)
                    * comb(16 - k, j)
                    * coef[lim] ** (6 - k)
                    * B ** (lim * (10 - j))
                )
                for n in range(shift, m + 1):
                    out[n] += (
                        const
                        * comb(n, shift)
                        * (factorial(shift) // factorial(lim) ** ties)
                        * a[n - shift]
                    )
    return [F(x, (16 * B) ** n) for n, x in enumerate(out)]


def errors(m, A):
    b = spectral()
    masses = group_masses(m, A)
    eff = [
        (b + F(49, q - 2) * x) * F(896 * A, 28000) ** i for i, x in enumerate(masses)
    ]
    print("annihilation mass", A, -log2(masses[-1]))
    return eff


if __name__ == "__main__":
    density5()
    errors(24, 38000)
    errors(38, 4900)


def field_check():
    assert F(99 * 1712, p) < F(1, 1000)
    assert (
        5 * density * sum((F(i * i) - F(683, 2)) ** 2 for i in range(-32, 32)) / 64
        < 560000
    )
    assert 750**2 > 560000
