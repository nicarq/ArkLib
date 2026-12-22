from fractions import Fraction as F
from degree import a, b, S, rr, up
from levels import H, W2
from coefficients import pi_bounds
from math import ceil

B = F(99, 8)
eps = F(100309, 10**9)
density = F(1003291, 10**6)


def width0(n0):
    assert n0 >= 100000
    t = F(1, 1700)
    assert t <= b / a
    small = rr * S * b * up(t) / (2 * (b + a * t))
    M = t * (n0 - 1)
    assert M >= 58
    L = M // 2
    remainder = F(1, 2**L) * up(M)
    large = (
        2
        * up(W2)
        * up(F(n0, n0 - 1))
        * (up(F(50000, 314159)) * (1 + 1 / (4 * M)) + remainder)
    )
    return max(small, large)


def main():
    assert H <= B
    assert pi_bounds(10**20)[0] > F(314159, 100000)
    print("W, probability limit reached ppb, raw ppb")
    print(float(up(W2)), float(eps * 10**9 / B), float(eps * 10**9 / (B * density)))
    assert 8079 * B * density <= 100309
    early = F(1000421, 10**6)
    cutoff = int(eps * 10**9 / (B * early))
    assert cutoff * B * early <= 100309 < (cutoff + 1) * B * early
    print("early selection sufficient raw billionths", cutoff)
    for n in [100000, 500000, 1000000, 1500000]:
        print("minimum n, uniform 1/sqrt(n) coefficient", n, float(width0(n)))
    c = width0(1500000)
    first = ceil((c / eps) ** 2)
    assert first == 1518316
    print("first n sufficient for 100309 ppb width by final coefficient", first)
    for n in [first, 2**21, 2**22, 2**24, 2**28]:
        width = ceil(c * up(F(1, n), 10**27) * 10**9)
        work = 1 + (n - 1) * eps / B + 2 * up(W2) * up(F(n)) / B
        cum = F(0)
        l = 1
        for sn in [100000, 500000, 1000000, 1500000, n]:
            r = min(sn, n)
            w = width0(l) if l >= 100000 else up(W2)
            cum += w * 2 * (up(F(r)) - up(F(l)) + F(1, 10**15)) + w * up(F(1, l))
            l = r
        sharper = 1 + (n - 1) * eps / B + cum / B
        if n == 2**21:
            assert width == 85351 and sharper < F(48548, 1000)
        if n == 2**22:
            assert width == 60352 and sharper < F(77530, 1000)
        print(
            "n, width ppb, work below diagnostic, refined work",
            n,
            width,
            ceil(1000 * work) / 1000,
            ceil(1000 * sharper) / 1000,
        )


if __name__ == "__main__":
    main()
