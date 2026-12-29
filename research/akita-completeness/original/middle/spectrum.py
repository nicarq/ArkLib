import sys
from fractions import Fraction as F
from functools import cache
from math import ceil, log, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "l3"), str(ROOT / "terminal")]
from e4 import bigexp
from earlier import G, abs_hat

from terminal import Q

assert __debug__
S = 10**12
SPEC = [(1, 1), (2, 1), (3, 1), (2, 2), (1, 1, 1), (2, 1, 1), (1, 1, 1, 1)]


@cache
def transform(d):
    x = [(2 * (((a + 8) // 16 + 8) % 16) - 15) ** d for a in range(256)]
    coeff = [F(ceil(abs_hat(x, k) * S / 2**d), S) for k in range(129)]
    assert coeff[0] == (0, 0, F(85, 4), 0, F(12937, 16))[d]
    for i in range(16, 129, 16):
        assert coeff[i] <= F(1, S)
        coeff[i] = F(0)
    folded = [F(0)] + [
        2 * (coeff[k] + coeff[128 - k]) if k < 64 else 2 * coeff[64]
        for k in range(1, 65)
    ]
    return folded


def check():
    for a in range(129):
        assert abs_hat([1] * 16, a) <= G ** min(228, a * a)
    for d in range(1, 5):
        h = transform(d)
        print(d, float(sum(h)), [float(x) for x in h[1:5]])
        assert sum(h) <= [0, 28, 58, 1448, 4364][d]
    p = F(8, 25)
    prefix = 2**98 * p**31 * (1 - p) ** 97
    q = (1 - p) ** 2
    err = F(0)
    for ds in SPEC:
        r = len(ds)
        rho = max(
            1 - q + q * G ** (2 * r * 81),
            q + p * p + 2 * p * (1 - p) * G ** (2 * r * 114),
        )
        a = F(ceil(rho * 10**12), 10**12)
        c = a ** (1408 // r) / prefix**11
        mass = prod(sum(transform(d)) for d in ds)
        tail = c * mass**2
        target = F(1, 10 ** (20 - 4 * r))
        err += tail / target**2
        print(ds, -log(float(c)), -log(float(tail)), float(target))
    print("negative log", -log(float(err)))
    assert err * bigexp(102) < Q


if __name__ == "__main__":
    check()
