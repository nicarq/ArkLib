from fractions import Fraction as Q
from functools import cache
from math import comb, ceil
from pathlib import Path
import sys
from guide import root

sys.path.insert(0, str(root / "pooledcost/coupled/middle"))
from angles import R, C, up

assert __debug__


def low(x):
    return (x + 8) % 16 - 8


def mid(x):
    return low((x - low(x)) // 16)


def signs():
    rho = Q(925, 1000)
    for k in range(1, 8):
        if k == 4:
            continue
        assert all(abs(C[16 * k * j % 256]) + 1 <= R * rho for j in range(1, 4))
    coeff = []
    for k in range(1, 8):
        s = sum(
            (0 if x == 8 else low(x)) * C[(64 - 16 * k * x) % 256] for x in range(16)
        )
        coeff.append(Q(abs(s) + 56, 8 * R))
    assert coeff[3] <= Q(10001, 10000)
    assert sum(coeff) - coeff[3] < 12
    assert 92 * rho < 91
    a = 24 + Q(85, 2) * rho**90
    b = Q(10001, 10000) + 12 * 91 * rho**89
    assert a <= 32 and a + 8 * b <= 53 and a + (a + 8 * b) / 256 <= Q(257, 8)
    assert a + 32 * b <= Q(2427, 8)
    print("n>=90 correction upper (short,long)", float(a + 8 * b), float(a + 32 * b))
    print("low square, short joint upper", float(a), float(a + (a + 8 * b) / 256))


def support():
    left = 2**98
    forced = set()
    mass = [0] * 128
    for k in range(31, 0, -1):
        if not left:
            break
        n = max(j for j in range(k, 129) if comb(j, k) <= left)
        for j in range(n):
            mass[j] += comb(n - 1, k - 1)
        for j in forced:
            mass[j] += comb(n, k)
        left -= comb(n, k)
        forced.add(n)
    assert left == 0 and sum(mass) == 31 * 2**98
    assert max(mass) * 1000 <= 246 * 2**98
    bound = max(Q(62) - Q(sum(mass[j::4]), 2**98) for j in range(4))
    print("maximum colex weight", float(bound))
    assert bound <= Q(54408, 1000)


def power(x, n, sgn):
    y = R
    while n:
        if n % 2:
            y = sgn * (sgn * y * x // R)
        n //= 2
        if n:
            x = sgn * (sgn * x * x // R)
    return y


def l1():
    assert sum(mid(x) ** 2 for x in range(256)) == 21.5 * 256
    coef = [sum(mid(x) ** 2 * C[k * x % 256] for x in range(256)) for k in range(129)]
    mag = [up(abs(x) + 5504, 128) for x in coef]
    co1 = (abs(coef[1]) - 5504) // 128
    assert co1 > 0 and coef[1] < 0 and coef[3] < 0 and coef[128] == 0
    assert sum(mid(x) ** 2 * (-1) ** x for x in range(256)) == 0
    assert all(C[3 * j] > 1 for j in range(1, 5))
    best = (up(5053 * R, 256), 0, 5000, 0)
    for u in range(1, 5):
        table = [min(R, abs(C[k * u % 256]) + 1) for k in range(128)]
        for lo in range(5000, 54561, 100):
            hi = min(54560, lo + 100)
            n = lo // (u * u)
            first = co1 * power(C[4] - 1, (hi + 15) // 16, 1)
            tail = sum(mag[k] * power(table[k], n, -1) for k in range(2, 128) if k != 3)
            v = 43 * R // 2 + up(tail - first, R)
            best = max(best, (v, lo, hi, u))
    print("L1 middle upper and maximizing comparison", float(Q(best[0], R)), best)
    assert best[0] * 224 <= 4840 * R
    assert Q(224 * 31 * 16 * 56, 14400) <= 433
    q = 2**32 - 99
    assert 4816 * Q(2**32, q) + 14336 * Q(11, q**4) <= 4817
    assert Q(2**31, q) < Q(501, 1000)


def equality(A):
    n = 2 ** len(A)
    f = {0: 1}
    for a in A:
        f = {
            x: f.get(x - a, 0) + f.get(x + a, 0)
            for x in {z + h for z in f for h in (a, -a)}
        }
    sq = Q(sum(m * low(x) ** 2 for x, m in f.items()), n)
    corr = sq - Q(2 * sum(m * x * low(x) for x, m in f.items() if low(x) != -8), n)
    return sq, corr, sq + corr / 256


if __name__ == "__main__":
    support()
    signs()
    l1()
    assert equality([15] * 15)[1] == Q(2427, 8)
    assert equality([3] * 7)[1] == 53
    assert equality([4] * 2)[2] == Q(257, 8)
