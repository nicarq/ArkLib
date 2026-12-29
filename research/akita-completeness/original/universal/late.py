import sys
from fractions import Fraction as Q
from math import ceil, factorial, log
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from grid import IMAGE, MODULUS, UNIT, mgf, mul, power

assert __debug__


def lower(x):
    n = ceil(x)
    assert n >= 1
    v = x / n
    a = sum(v**i / factorial(i) for i in range(22))
    b = (UNIT * a) // 1
    out = UNIT
    while n:
        if n & 1:
            out = out * b // UNIT
        n //= 2
        b = b * b // UNIT
    return out


def moment(n, base, k, t):
    low = [x * x for x in range(-base // 2, base // 2)]
    high = [0, 1, 1, 4] if base != 16 else [0]
    mg = UNIT
    for w, c in [(1, 32 * n), (2, 96 * n)]:
        factor = mul(power(mgf(low, t * w), k), mgf(high, t * w))
        mg = mul(mg, power(factor, c))
    return mg


def bound(row, p):
    _name, n, base, k, cap, _, _, _, step, _ = row
    s = Q(round(step * float(p) ** 0.5), 10**6)
    v = s / p
    mg = moment(n, base, k, v)
    H = ceil((96 + float(p) * (log(mg) - log(UNIT))) / float(s)) + 1
    assert mg < lower((s * H - 96) / p)
    density = power(ceil(UNIT * Q(2**32, MODULUS)), 128 * n)
    assert density * 2**138 < lower(Q(96))
    return H, cap // 31 - H, int(10**6 * s)


if __name__ == "__main__":
    for p in [Q(1), Q(7, 8), Q(3, 4), Q(2, 3), Q(1, 2), Q(1, 3), Q(1, 4), Q(1, 8)]:
        print(p, *[bound(x, p) for x in IMAGE[1:]])
