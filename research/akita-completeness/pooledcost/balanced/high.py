from math import comb, factorial, isqrt
from fractions import Fraction as F
from opening import Q
import digit_grid


def ceilroot(x):
    return 1 + isqrt((x.numerator - 1) // x.denominator) if x > 0 else 0


def root4(x):
    return 1 + isqrt(isqrt((x.numerator - 1) // x.denominator)) if x > 0 else 0


density = F(201, 200)
select = F(251, 250)
sig = F(352, 7)
mu = F(28) / sig


def ez(n):
    return sum(F(factorial(n) * comb(n, j), factorial(j)) * mu**j for j in range(n + 1))


Et = (16 * sig) ** 4 * (ez(4) + 126 * ez(2) * 2 + 63 * 24 + 63 * 62 * 4)
Rt = root4(density * Et)
Eh = 224 * (83776 + 3 * 31 * 16 * 110 * F(322, 100)) / 126976
assert F(322, 100) ** 4 > select * 105
assert Eh < 1078 and Rt <= 9381
U0 = 520800
K = 713


def counts1():
    hist = [1]
    for i in range(128):
        w = 2 - int(i % 4 == 0)
        fresh = [0] * (len(hist) + 64 * w)
        for x in range(-8, 8):
            for j, v in enumerate(hist):
                fresh[j + w * x * x] += v
        hist = fresh
    assert sum(hist) == 16**128
    return hist


def constants(hist):
    extra = root4(
        density * sum(t * max(0, j - 5800) ** 4 for j, t in enumerate(hist)) / 16**128
    )
    assert extra <= 81 and U0 == 25 * 14336 + 28 * 5800
    all_counts = set()
    for j in range(512):
        xs = [(171 * (j - 2)) % 512 + 512 * k for k in range(60)]
        counts = tuple(
            sum(t < 12288 and (t // 16) % 3 == a for t in xs) for a in range(3)
        )
        all_counts.add(
            counts
            + (
                sum(12288 <= t < 15808 for t in xs),
                sum(15808 <= t < 29696 for t in xs),
                sum(29696 <= t for t in xs),
            )
        )
    assert all_counts == {(8, 8, 8, 6, 28, 2), (8, 8, 8, 7, 27, 2)}
    a = digit_grid.compare()
    assert a <= 2122058
    lowR = root4(F(8 * 7168 * 103000**3))
    midU = root4(F(224**4 * a))
    eighth = F(sum(d**8 for d in range(-8, 8)), 16)
    assert eighth == F(4074001, 2) and eighth >= 4**8
    e1U = root4(224**4 * (eighth * F(2**32, Q) + F(11 * 8**8, Q**4)))
    assert (lowR, midU, e1U) == (88972, 8550, 8463)
    print("L1 low R and middle U, E1 U", lowR, midU, e1U)
    Rs = max(
        lo * lowR + 8 * md * midU + 8 * hi * 1078 + 8 * e * e1U + t * Rt + u * 103000
        for lo, md, hi, e, t, u in all_counts
    )
    assert Rs == 2261183
    print("combined R", Rs)
    k = F(189, 155) * (11 + F(1774, 1000) * F(14, 100000) * Rs) + F(
        3 * 54408, 126976000
    ) * (8 * 1078 + 28 * 81)
    print("T1 U,R high U upper K upper rounded", extra, Rt, 1078, k, K)
    assert k <= K


def high(x):
    v = F(54408, 1000) * U0 + F(126976, 3) * x
    a = (3 * v + 448 * 83776) / 126976
    b = (v + 17**2 * 28672 + 34 * ceilroot(v * 28672)) / 65536
    return min(a, b)


density2 = F(200, 199) * F(1000421, 10**6)
eps = F(205, 10**12)
assert eps > F(204, 10**12) + select * 218 * F(1, 2**289)
assert density >= select * F(2**32, Q) ** 1024
floor = F(1, 65536)
goal = F(1, 250)


def budget(theta):
    return goal / density2 - eps / density2 - floor - theta
