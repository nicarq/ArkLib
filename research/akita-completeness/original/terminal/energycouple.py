from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO

from radial import A, C, G, V, option

assert __debug__
rho = 977
smax = F("5.91") / 10**6


def check():
    assert smax * rho <= V
    ratios = []
    for j in range(40, 103, 2):
        with redirect_stdout(StringIO()):
            _, q, _, saving = option(j)
        b = (saving - V * C - 2 * q * G) / (2 * (G**2 - (G - A) ** 2))
        s = 224 * (q + 2 * A * b) / 10**6
        v = q / (4 * A) + b
        ratios.append(v / s)
        assert 0 < v <= rho * s and 0 <= b <= F(".106") * q
    print("max", float(max(ratios)))


def direct():
    from dualcert import rate
    from law import exp
    from projection import lg

    a = F(".2625")
    table = [
        (58, 140000, 36),
        (60, 500000, 34),
        (62, 940000, 32),
        (64, 1400000, 30),
        (68, 2000000, 28),
        (72, 2650000, 26),
        (74, 3000000, 25),
        (76, 3350000, 24),
        (78, 3700000, 23),
        (80, 4100000, 22),
        (84, 4900000, 20),
        (88, 5750000, 18),
        (96, 6700000, 16),
    ]
    for j, e, m in table:
        with redirect_stdout(StringIO()):
            t, l = rate(j, 2)
            u, k = rate(j, 1)
        assert u == t and k >= l
        tr = F(224 * (e + 2400 * 56 + 192 * 224), 10**6)
        op = min(F(m), tr / 2)
        assert 2 * a * t * op < 1
        cost = tr * lg(1 / (1 - 2 * a * t * op)) / (2 * op)
        assert l + 603 * t - cost > 96
        print(j, e, m, float(l + 603 * t - cost), flush=True)

    def mass(z):
        return 1 / exp(F(z), False)

    assert mass("90.17") + mass(94) + mass(96) + F(1, 2**138) < F(1, 2**130)
    assert mass("87.74") + mass(94) + mass(96) < F(1, 2**108)


if __name__ == "__main__":
    direct()
    check()
