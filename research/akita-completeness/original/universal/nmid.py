import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / s) for s in ("terminal", "l3")
)
from math import ceil, factorial

from center import char
from nfixed import D, exp
from nshift import grades
from rawlinear import F, P, cos_range, powup, root, sin_range


def calc():
    for g, r, b, m, L, v in grades:
        b, L = F(b), F(L)
        d = {8: 1055, 20: 1033, 45: 999, 100: 945, 180: 886}[g]
        n = {8: 171, 20: 188, 45: 213, 100: 254, 180: 298}[g]
        assert any(
            (1 + F(".246") * (F(exp(D(k) / 8)) - 1)) ** 512 * F(exp(-D(n) * k / 8)) * 64
            < F(1, 2**g)
            for k in range(1, 17)
        )
        u = 0
        for h in range(1, 15):
            if h < 4:
                z = 1
                for k in (2, 4, 8):
                    z *= F(cos_range(k * h)[0], P)
                si, sl = F(sin_range(2 * h)[1], P), F(sin_range(2 * h)[0], P)
                e = (
                    F(sin_range(8 * h)[1], 2 * cos_range(8 * h)[0])
                    + F(4, 7) * ((1 + F(31416 * h, 2560000)) / z - 1) / 8
                ) / (1 - 1 / (8 * z)) + (1 / (8 * z)) ** 10
                R = (root(1 - F(48, 49) * sl**2) + 2 * si * e) * F(
                    cos_range(2 * h)[1] * cos_range(4 * h)[1], P**2
                )
                assert R >= char(h)
                m = powup(char(h), 1364 - n) * powup(R, n)
            else:
                m = F(exp(-D(".00153") * d * h * h))
            u += m * F(P, 16 * sin_range(2 * h)[0])
        print(g, n, float(u))
        u = F(ceil(u * 1000), 1000)
        v, W = min(
            (
                ceil(
                    224
                    * (
                        F("21.25")
                        + 2
                        * max(
                            F("2.7") * u
                            + r
                            * sum(
                                b**i * y ** (i - 2) / factorial(i)
                                for i in range(2, r + 1)
                            ),
                            r * (b + u) / y,
                        )
                    )
                    * 8
                    / r
                ),
                y,
            )
            for y in (F(i, 100) for i in range(50, 164))
        )
        print(u, v, W)
        if g in (45, 180):
            assert u <= {45: F(".876"), 180: F("1.026")}[g]
            assert v <= {45: 16564, 180: 48009}[g] and W <= F("1.34")
            assert F(1, 2) / (
                F("3.14159") / 16 - (F("3.14160") / 16) ** 3 / 6
            ) + W / 12 < F("2.7")


if __name__ == "__main__":
    calc()
