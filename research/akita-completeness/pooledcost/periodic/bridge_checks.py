from math import comb
from fractions import Fraction as F
from functools import cache


def miss(p, r):
    return sum(
        F(comb(1024, k) * p**k * (1000 - p) ** (1024 - k), 1000**1024) for k in range(r)
    )


@cache
def distribution(a, b):
    w = [comb(a, i) for i in range(a + 1)]
    for _ in range(b):
        w = [x + y for x, y in zip(w + [0, 0], [0, 0] + w, strict=True)]
    assert sum(w) == 2 ** (a + b)
    return w


def bridge(a, b, M):
    w = distribution(a, b)
    out = w
    for k in (1, 2):
        data = []
        for H in range(len(out) + len(w) - 1):
            row = [0] * (M // 2)
            for i in range(max(0, H - len(out) + 1), min(len(w), H + 1)):
                row[i % (M // 2)] += w[i] * out[H - i]
            data.append(max(row))
        out = data
        yield F(sum(out), 2 ** ((k + 1) * (a + b) + k))


def check(a, b):
    p = 64 * (miss(484, a + 4) + miss(133, b)) + 64**4 * miss(175, 4)
    print(a, b, "bad", float(p))
    for M in (32, 64, 128):
        x, y = bridge(a, b, M)
        print("T mod", M, "C1", float(x), "sqrt C2", float(y) ** 0.5, flush=True)


if __name__ == "__main__":
    for a, b in [(320, 48), (336, 52), (352, 56), (369, 60)]:
        check(a, b)
