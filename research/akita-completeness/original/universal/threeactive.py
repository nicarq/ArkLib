from bisect import bisect_left
from fractions import Fraction as F
from math import comb
from pathlib import Path

import orderprice as o

assert __debug__

C = [
    int(line.split()[1])
    for line in (Path(o.__file__).resolve().parents[1] / "l3" / "pairprice.txt")
    .read_text()
    .splitlines()
]
assert sorted(C) == C and C[-1] == o.U[-1]
D = [0]
for i in range(1, len(C)):
    D.append(max(D[-1], o.U[min(i, len(o.U) - 1)] - C[i]))


def bill(h, c, s=3, d=1, cap=28):
    b = x = 0
    for n, m in ((9, 432 // d), (10, 80 // d)):
        a = o.tails(n)
        a0 = o.tails(n - 1)
        for i in range(1, len(C)):
            t = 50 * i - 49
            u = 50 * bisect_left(o.U, C[i - 1] + 1) - 49
            q = max(
                a[min(len(a) - 1, max(0, t - h))], a0[min(len(a0) - 1, max(0, u - h))]
            )
            y, z, k, _ = o.choice(q, m, s, c)
            if k:
                assert q == a[min(len(a) - 1, max(0, t - h))]
            b += y * (C[i] - C[i - 1]) * d
            x += z * (C[i] - C[i - 1]) * d
            if y + z > cap * o.B:
                y = cap * o.B
                z = 0
            b += y * (D[i] - D[i - 1]) * d
            x += z * (D[i] - D[i - 1]) * d
    return F(b, 512 * o.B * o.UNIT), F(x, 512 * o.B * o.UNIT)


if __name__ == "__main__":
    assert len(o.U) <= len(C) and C[0] == 0
    rho = F(2**32, 2**32 - 99)
    assert rho**2560 < F(1001, 1000)
    err = F(1001, 1000) * sum(
        comb(m * 8, 5) for m in (6, 8, 10, 10, 10, 10, 10)
    ) / 2**34 + F(1, 2 ** (18000 - 136))
    assert err < F(755, 100000)
    for h, c, d in [(1024, 154, 1), (448, 141, 4)]:
        b, x = bill(h, c, 3, d, 28)
        total = err + x / 16 / (F(39, 40) - b)
        print(h, c, d, float(b), float(x), float(err), float(total))
        bu, xu, tu = (967334, 8644, 78014) if d == 1 else (966157, 9102, 71870)
        assert b * 10**6 < bu and x * 10**6 < xu and total * 10**6 < tu < 85000
