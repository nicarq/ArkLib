import sys
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "l3"))
import earlier
import propagate as p

assert __debug__


@cache
def distribution(mu, var):
    key = (mu, var)
    earlier.BUDGET[key] = (0, 0, 0, mu, var)
    return p.mix(key)


def exponent(g, a, A, B, mu, var):
    d, law = distribution(mu, var)
    unit = p.STEP**2 * p.ONE
    den = d * unit**4
    numerator = 1
    for lo, hi in [(0, 16), (16, 80), (80, 112), (112, 128)]:
        cols = [
            (
                4 if 80 <= j < 240 else 5,
                (A if j < 240 else B) + (224 if 80 <= j < 272 else 0),
            )
            for j in range(lo, 512, 128)
        ]
        fs = [p.spline(n, r, a, 512 // g) for n, r in cols]
        tot = 0
        for x, q in law:
            i, l = divmod(x, p.STEP)
            z = q
            for f in fs:
                y, b, c = f[i]
                z *= y * p.STEP**2 + b * p.STEP * l + c * l * l
            tot += z
        numerator *= tot ** (hi - lo)
    limit = int(Q(39, 40) * g * a)
    cost = p.up(numerator, den**128)
    return limit - (cost - 1).bit_length()


if __name__ == "__main__":
    for g, a in [(64, Q(7, 2)), (128, Q(2)), (32, Q(6))]:
        for A, B in [
            (6250, 1000),
            (6000, 1000),
            (5800, 800),
            (5500, 500),
            (6500, 1000),
            (6000, 1500),
            (5250, 750),
            (7000, 1000),
        ]:
            print(
                g,
                a,
                A,
                B,
                [
                    exponent(g, a, A, B, 10700, v * 1000)
                    for v in (550, 650, 800, 1000, 1500, 2000, 3000)
                ],
                flush=True,
            )
