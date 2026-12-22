from fractions import Fraction as F
from math import ceil, comb

import counts as C
from binary import fzero, pivot
from counts import B
from tailsingle import evaluate, numerator, poly

q = C.Q
rho = F(2**32, q) ** 256
setup = F(1, 2**12000)
factor = F(10**10, 10**10 - 15)
cancel = F(1, 2**128) * F(10**10, 10**10 - 32792826)


def nohit(start, length):
    out = F(0)
    for k in range(16):
        window = {(8 * k - j) % 128 for j in range(start, start + length)}
        forced = set()
        for n, t in C.layers():
            if not forced & window:
                out += F(comb(n - sum(j < n for j in window), t), B)
            forced.add(n)
    return out


def tail(h, t):
    vals = []
    for d in range(1, 9):
        _, sq = poly(d)
        x = min(evaluate(sq, k) for k in range(t, 9521))
        if x > 0:
            vals.append((numerator(d, h) / F(x), d))
    return min(vals)


if __name__ == "__main__":
    from signeddefect import defect

    eps = fzero()
    for d in [0, 255, 383, 479, 511, 543, 575]:
        one = factor * (eps + defect(d))
        print("pair", 28672 - d, "upper ppb", ceil(10**9 * one))
        for t in range(8, 15):
            a = comb(16, t) * pivot(8 * t, False)
            val = factor * (32 * (a + setup + rho / 2**256) + 512 * defect(d))
            if t == 10 and d == 255:
                assert val < F(2243, 10**13)
            print(
                "count", 32 * (t - 1) + 1, "threshold", 28672 - d, "upper", float(val)
            )
