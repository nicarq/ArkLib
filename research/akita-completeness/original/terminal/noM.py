import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "universal"))
from fractions import Fraction as F
from math import ceil, log

import pairedshape as P
import reflected as R
from tilt9 import logcell

assert __debug__
targets = (0, 622, 681, 743, 808, 841, 943, 978, 1348, 712, 775)
allocation = (10, 8, 6, 4, 3)
w = (0, 63, 63, 63, 62, 62, 60, 60, 55, 64, 63)


def missing(t, step, d, p):
    phi = F(9 * step, 1024 * 10**7)
    eps = t / phi - 1
    y = F(ceil(10**12 * phi * (1025 + 1 / eps) / p), 10**12)
    assert y < R.beta
    c = 19400
    mean = 224 * (171 * F(".66") ** 31 + F(".033") / 2)
    extra = R.maxvar[d] * (F(R.m.bigexp(y * c), R.Q) - 1 - y * c) / c**2
    cap = R.tail() * F(R.Q, R.m.explow((R.beta - y) * c))
    return 16 * p * (y * R.B + R.lg(1 + y * mean + extra + cap))


def change(i, high, active):
    step = 60 if high else P.steps[i]
    s = F(9 * step, 10**7)
    d = min(7, i if i < 9 else i - 3)
    raw, _ = P.m.raw(step, P.m.maxj[d], 1)
    t = F(ceil(raw * 10**13), 10**7)
    u = s * P.theta / t
    assert s <= u < F(".000098304")

    def premium(x):
        return (s / x) * logcell(x, True) - logcell(s, False)

    if active:
        Z = u / F(".94")
        V = u / F(".44")
        assert Z < F(".000105") and V < F(".000224")
        return 48 * premium(Z) + 8 * premium(V)
    omega = F(65 if high else w[i], 100)
    z = u / (omega - F(".06"))
    assert z < F(".000201")
    assert missing(raw, step, d, F(1, 2)) == R.missing(raw, step, d)
    diff = missing(raw, step, d, 1 - omega) - R.missing(raw, step, d)
    return diff + 56 * premium(z) - t * F(217, 4) * 38528 * 10 / 10**6


def check():
    common = (
        P.m.outside() + 80 * P.upper(-108) + F(1, 2**171) + F(1, 2**136) + F(1, 2**140)
    )
    total = [common, common]
    both = common
    for high in (True, False):
        for i in range(1, 9) if high else range(1, 11):
            price = P.price(i, high, F("8.48"), allocation)[0]
            charge = [F(ceil(change(i, high, a) * 10**6), 10**6) for a in (False, True)]
            p = P.upper(F("-30.91") if high else F(targets[i], 1000)) * price
            for a in (False, True):
                total[a] += p * P.upper(charge[a])
            both += p * P.upper(max(charge) + F(1, 10**6))
            print(high, i, *(round(float(x), 5) for x in charge), flush=True)
    print("nats", *(-log(float(x)) for x in [*total, both]), flush=True)
    assert both < F(1, 2**130) and both * P.upper(F("90.33")) < 1


if __name__ == "__main__":
    check()
