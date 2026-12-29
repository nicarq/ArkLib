import itertools
from math import comb, lcm

assert __debug__

N = 127
k = 31
den = comb(N, k)
K = [
    sum((-1) ** l * comb(i, l) * comb(N - i, k - l) for l in range(k + 1))
    for i in range(N + 1)
]


def bisect(z):
    a, b = [z[0]], [z[-1]]
    while len(z) > 1:
        z = [x + y for x, y in itertools.pairwise(z)]
        a.append(z[0])
        b.append(z[-1])
    return tuple(tuple(x << (len(a) - 1 - i) for i, x in enumerate(v)) for v in (a, b))


def replay():
    for b in range(N + 1):
        m = max(k, b)
        for i in range(N - b + 1):
            z = K[i : i + b + 1]
            if max(z) * 10**5 <= den:
                continue
            if b < k:
                z = [
                    sum(
                        comb(b, j) * comb(k - b, l - j) * z[j]
                        for j in range(max(0, l + b - k), min(l, b) + 1)
                    )
                    for l in range(m + 1)
                ]
            else:
                z = [x * comb(b, j) for j, x in enumerate(z)]
            u = N - 2 * i
            v = u - 2 * b
            p = [(den * comb(m, l) - 10**5 * x) for l, x in enumerate(z)]
            g = [
                (den * comb(m, l) - 10**5 * x) * N**k
                + den
                * 10**5
                * sum(
                    comb(m - k, l - j) * comb(k, j) * u ** (k - j) * v**j
                    for j in range(max(0, l + k - m), min(l, k) + 1)
                )
                for l, x in enumerate(z)
            ]
            C = lcm(*(comb(m, j) for j in range(m + 1)))
            p = [x * (C // comb(m, j)) for j, x in enumerate(p)]
            g = [x * (C // comb(m, j)) for j, x in enumerate(g)]

            def recur(p, g):
                if min(p) >= 0 or min(g) >= 0:
                    return True
                assert max(p[0], g[0]) >= 0 and max(p[-1], g[-1]) >= 0
                (a, b), (c, d) = bisect(p), bisect(g)
                return recur(a, c) and recur(b[::-1], d[::-1])

            assert recur(p, g)


if __name__ == "__main__":
    replay()
    print("passed")
