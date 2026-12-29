from itertools import pairwise

from e4 import F, Q, bigexp, comb, log

assert __debug__
p = 2**32 - 99
q = p**4


def test_grid():
    a = []
    k = []
    for i in range(6):
        n = 32**i
        k.append(round(F(p, n * 32)))
        a.append(16 * abs(k[-1] - F(p, n * 32)) + F(16 * (n - 1), 31 * n))
    assert k == [134217725, 4194304, 131072, 4096, 128, 4]
    assert 31 * (k[0] + k[1]) < p and all(x > 31 * y for x, y in pairwise(k))
    assert max(a) < F(21, 10)
    assert 1344 * (4 + sum(F(256, 3) + 16 * t + t * t for t in a)) + 1 < 826000
    B = sum(F(512, 3) + 16 * t for t in a)
    assert 1344 * B < 1500000 and B < 1120
    assert F(512 + 64 * F(21, 10)) / F(314, 100) ** 2 < 66
    assert 4 * F(66, p - 1) < F(1, 1000000)
    assert 2 * F(66**2, 3 * 31**3) < F(32, 100) ** 2
    v = [
        F(1024**2, 80) + 4096 * x + F(4096, 12) * x * x - (F(256, 3) + 16 * x) ** 2
        for x in a
    ]
    assert sum(v) < 43327 and max(v) < 100**2
    assert sum(v) + 36 + 30 * 2 * 100 * F(33, 100) < 46000


def upmom(m):
    V = 46000
    B = 1120
    out = [1] + [0] * m

    def conv(a, b):
        return [
            sum(comb(k, i) * a[i] * b[k - i] for i in range(k + 1))
            for k in range(m + 1)
        ]

    for w, n in [(1, 192), (2, 576)]:
        t = [1, 0] + [V * B ** (k - 2) * w**k for k in range(2, m + 1)]
        while n:
            if n % 2:
                out = conv(out, t)
            n //= 2
            t = conv(t, t)
    return out[-1]


def run():
    test_grid()
    m = 40
    V = upmom(m)
    bias = F(1, 2**210) * 1500000**m

    def tail(x):
        return F(V + bias, (x - 826000) ** m)

    s = F(89, 1000000)
    N = 2 * 4096
    total = 0
    for x in range(1050000, 1790000, 10000):
        cost = N * tail(x) * F(bigexp(s * (x + 10000 - 705000)), Q)
        total += cost
    print(
        "relative",
        float(total),
        "absolute tail exponent",
        -log(float(N * tail(1790000))),
    )
    assert total < F(1, 1000)
    assert N * tail(1790000) * bigexp(105) < Q


if __name__ == "__main__":
    run()
