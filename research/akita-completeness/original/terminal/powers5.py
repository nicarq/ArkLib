from math import ceil, comb, log
from pathlib import Path

import bias
import law
from kernel5 import errors

from terminal import F, density, p

assert __debug__


def binmom(m):
    G = 2**20
    for j, z in enumerate([1335296, 545152, 532806, 532613], 1):
        n = 64**j
        x = 32 * abs(round(F(p, 64 * n)) - F(p, 64 * n)) + F(32 * (n - 1), 63 * n)
        assert int(G * x) == z
    assert 1 + F(2048 + 4 * 68 * 2, G) < 2
    hist = [
        tuple(map(int, line.split()))
        for line in Path("bins5.hist").read_text().splitlines()
    ]
    assert sum(q for i, q in hist) == p
    out = [1] + [0] * m
    M = [sum(q * (i - 1824) ** k for i, q in hist) for k in range(m + 1)]
    assert abs(F(M[1], p)) < 1
    for w, n in [(1, 128), (2, 384)]:
        t = [x * w**k for k, x in enumerate(M)]
        out = bias.conv(out, bias.power(t, n))
    return [F(t, p**512 * 28000**k) for k, t in enumerate(out)]


def fit(v, d):
    v = [F(round(y * 10**72), 10**72) for y in v]
    p = [1]
    q = []
    a = 1
    for n in range(d):
        w = bias.mul(p, p)
        b = bias.dots(w, v)
        t = bias.dots(w, v[1:]) / b
        r = [0] + p
        for i, x in enumerate(p):
            r[i] -= t * x
        for i, x in enumerate(q):
            r[i] -= b / a * x
        q, p, a = p, r, b
    return [F(round(x * 10**16), 10**16) for x in p]


def shiftpoly(pp, t):
    return [
        sum(comb(i, j) * x * t ** (i - j) for i, x in enumerate(pp) if i >= j)
        for j in range(len(pp))
    ]


def independent(pp, v, bins):
    total = 0
    for j in range(len(pp) if bins else 1):
        y = [comb(i, j) * x for i, x in enumerate(pp) if i >= j]
        main = bias.dots(bias.mul(y, y), v)
        total += law.sqrt_up(main) * F(3 * 896, 28000) ** j
    return total**2 if bins else total**2 * density**512


def design(bins):
    m, A, mu, x = (
        (38, 4900, 1830, 1930000) if bins else (24, 38000, F(3423, 2), 1780000)
    )
    v = (
        binmom(m)
        if bins
        else [z / F(56000) ** k for k, z in enumerate(bias.moments(64, 4, m))]
    )
    pp = fit(v, m // 2)
    terms = shiftpoly(pp, F(x - 896 * mu, 28000))
    assert min(terms) > 0
    err = bias.dots([abs(t) for t in bias.mul(pp, pp)], errors(m, A))
    iid = independent(pp, v, bins)
    print("logs iid error", log(iid), log(err))
    top = F(ceil((iid + err) * 10**36), 10**36)

    def tail(y):
        assert y >= x
        z = F(y - 896 * mu, 28000)
        return 67 * top / sum(t * z**i for i, t in enumerate(pp)) ** 2

    return tail


if __name__ == "__main__":
    for mode in [False, True]:
        design(mode)
