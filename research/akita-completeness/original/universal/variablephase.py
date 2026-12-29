from math import comb

import linearcombo as calc
from linearcombo import F, cache, ceil, ex, logup, strategy
from renyiphase import kernels

assert __debug__


def counts(c, use15=True):
    pos = [k for k in range(1024) if (k // 16) % 3 == c]
    assert len(pos) in (336, 352)
    keep = use15 and all(k < 416 or k >= 448 for k in pos)
    n = [int(k >= 64) + int(k < 192 or k >= 576) + int(keep and k < 416) for k in pos]
    assert min(n) >= 1
    out = sorted(n)[:336]
    return tuple(out.count(r) for r in range(1, 4))


@cache
def single(T, c):
    N = 336
    Q = 10**12
    t = F(ceil(T * Q), Q * N)
    q = F(13, 1000)
    C = F(1, 1000)
    y = (
        1
        + q * t * t / 2
        + C * t**4 / 24
        + ex(t)
        - 1
        - t
        - t * t / 2
        - t**3 / 6
        - t**4 / 24
    )
    m = (1 - q) * t * t / 2 + t**3 / 6 + (1 - C) * t**4 / 24
    d = 10**20
    Y = ceil(d * y)
    total = Y**N
    cnt = counts(c)
    n = 3 + (c != 0)
    for j in range(1, N + 1):
        a, b = kernels(j)
        z = ceil(
            d
            * sum(
                k * (t * a ** (n + i) + m * b ** (n + i)) for i, k in enumerate(cnt, 1)
            )
            / N
        )
        total += comb(N, j) * Y ** (N - j) * z**j
    return logup(max(1, F(total, d**N)))


@cache
def phases(T, n):
    if n == 4:
        return single(T, 0)
    assert n == 5
    return (single(T, 1) + single(T, 2)) / 2


if __name__ == "__main__":
    print([counts(i) for i in range(3)], flush=True)
    for k in (50, 80, 90, 95, 100, 105, 110, 115, 120, 125, 130, 140, 150):
        L = F(k, 100)
        vals = [calc.branch(L, 1, *job, True, phases) for job in strategy(L)]
        print("combined", k, float(sum(vals) / 2), flush=True)
        cap = {
            50: 786,
            80: 966,
            90: 1043,
            95: 1085,
            100: 1130,
            105: 1178,
            110: 1229,
            115: 1284,
            120: 1343,
            125: 1410,
            130: 1475,
            140: 1624,
            150: 1817,
        }
        assert sum(vals) / 2 <= F(cap[k], 100)
        assert vals[0] < (F("13.2") if k <= 120 else F("17.63"))
