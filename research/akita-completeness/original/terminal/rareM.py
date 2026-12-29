from fractions import Fraction as F
from functools import cache
from math import ceil, comb, log

from pairedshape import Q, lg, m, missing, price, steps, upper

assert __debug__
q = 2**32 - 99
parts = ((0, 40, 48, 81), (40, 128, 108, 97), (128, 256, 0, 103))
limits = (0, 622, 681, 743, 808, 841, 943, 978, 1348, 712, 775)
alloc = (11, 8, 8, 4)


def verify():
    current = 0
    for threshold, top, power, bits in parts:
        assert threshold == current and threshold < top and ((power > 1) or top == 256)
        current = top
        for n in (64, 128, 256):
            groups = 256 // n
            test = F(groups * (12 * n) ** 4, q**4)
            k = threshold // groups + 1
            assert groups * (k - 1) == threshold
            assert test * 2**bits < comb(k + 3, 4)
    assert current == 256 and 2**103 * upper(-72) < 1
    assert 2 * upper(F("-.694")) < 1


@cache
def change(i, high, threshold, power):
    u = 60 if high else steps[i]
    d = min(7, i if i < 9 else i - 3)
    raw, _ = m.raw(u, m.maxj[d], 1)
    phi = F(9 * u, 1024 * 10**7)
    y = F(ceil(10**12 * 2 * phi * (1025 + 1 / (raw / phi - 1))), 10**12)
    if power:

        def lift(w):
            return max(
                sum(
                    F(m.bigexp(y * power * w * (16 - abs(j)) ** 2), Q)
                    for j in range(a - 8, 8, 2)
                )
                / 8
                for a in (0, 1)
            )

        z = threshold * 32 * F(".694") + 16 * (32 * lg(lift(1)) + 96 * lg(lift(2)))
        new = z / (2 * power)
    else:
        new = 8 * y * 224 * 256
    return upper(F(ceil((new - missing(raw, u, d)) * 10**6), 10**6))


def cost(L, allocation=alloc):
    totals = []
    for _, top, power, bits in parts:
        amount = F(0)
        for high in (True, False):
            for i in range(1, 9 if high else 11):
                opening = upper(F("-30.91") if high else F(limits[i], 1000))
                v = price(i, high, L, allocation)[0]
                amount += opening * v * change(i, high, top, power)
        totals.append(amount / 2**bits)
    print(
        float(L),
        *[round(-log(float(x)), 5) for x in (*totals, sum(totals))],
        flush=True,
    )
    return sum(totals)


if __name__ == "__main__":
    verify()
    for bound, target in [(178, 1001), (194, 986), (202, 978), (214, 967), (236, 946)]:
        a = cost(F(bound, 10))
        assert a * upper(F(target, 10)) < 1
    assert (a + upper(F("-90.20"))) * 2**130 < 1
    usual = F(0)
    for high in (True, False):
        for i in range(1, 9 if high else 11):
            opening = upper(F("-30.91") if high else F(limits[i], 1000))
            usual += opening * price(i, high, F("11.38"), alloc)[0]
    usual += m.outside() + 80 * upper(-108) + F(1, 2**171) + F(1, 2**136)
    print("zero loss", -log(float(usual)), "all", -log(float(a + usual)))
    assert usual * upper(F("90.20")) < 1
