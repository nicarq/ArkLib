import itertools
from functools import cache
from math import comb

from chunks import layers
from phasegrid import C, R

assert __debug__
D = 10**9


def up(a, b):
    return -(-a // b)


def loss(k):
    return 10**6 * (R - min(R, 1 + abs(C[16 * (k % 16)]))) // R


A, B, H = map(loss, [1, 3, 2])
assert (A, B, H, loss(4)) == (76120, 617316, 292893, 999999)
LAYERS = [(n, k, comb(n, k), 128 - n - (31 - k), (100 * n) ** k) for n, k in layers()]
assert all(q >= 0 and n >= k >= 0 for n, k, z, q, x in LAYERS)
assert sum(z for n, k, z, q, x in LAYERS) == 2**98


@cache
def colex(t):
    a = 0
    for n, k, q, r, den in LAYERS:
        h = 100 * n - min(t, 100 * (n - k))
        p = min(11200, t + 1)
        val = (11200 - p) * h**k + p * (h + 100 * r) ** k
        a += q * min(D, up(D * val, 11200 * den))
    return up(a, 2**98)


@cache
def second(n, d):
    xy = (H * n + 10**6 * d) // 10000
    w = n * 999999 // 10000
    return colex(xy), colex(w)


@cache
def odd(n, d, cap):
    vals = []
    for i in range(n + 1):
        a = min(cap, colex((A * i + B * (n - i) + H * d) // 10000))
        b = min(cap, colex((A * (n - i) + B * i + H * d) // 10000))
        vals.append((a, b))
    return vals


def upper(n, d, c, series):
    assert c[0] == D and c[1] == c[3] == c[5] == c[7] and c[2] == c[6]
    y, z = second(n, d)
    return (
        series[0] * D
        + series[8] * c[8]
        + (series[2] + series[6]) * min(y, c[2])
        + series[4] * min(z, c[4])
        + max(
            (series[1] + series[7]) * a + (series[3] + series[5]) * b
            for a, b in odd(n, d, c[1])
        )
    )


if __name__ == "__main__":
    values = [colex(i) for i in range(12801)]
    print("rates", A, B, H, "layers", len(LAYERS))
    assert all(0 <= b <= a <= D for a, b in itertools.pairwise(values))
    for n, d in ((64, 0), (64, 16), (64, 32), (64, 64)):
        print(n, d, second(n, d), odd(n, d, D)[-1])
