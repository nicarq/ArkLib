from fractions import Fraction as F
from math import comb, isqrt


def upper_root(x):
    return F(isqrt(x * 10**32 // 1) + 1, 10**16)


def check(alpha, B, K):
    p, a, a3, a4 = (F(comb(31, i), comb(128, i)) for i in range(1, 5))
    alpha, B, K = map(F, (alpha, B, K))
    assert a3 >= 3 * a4 and a - 6 * a3 + 9 * a4 >= 0 and p >= 3 * a
    M = (36 * a4 + (48 * (a3 - 3 * a4) + 8 * (a - 6 * a3 + 9 * a4)) / 128) / (4 * a * a)
    KD = ((upper_root(M) - B) / (1 - B)) ** 2
    q = a / (alpha * p * p)
    v = 2 * q * (F(1, 2) - F(1, 128))
    J = (3 * a * (1 + v) / p**2 + (p - 3 * a) / (p**3 * 128 * alpha)) / alpha
    assert v <= 2
    F4 = max(9, J)
    w = (1 + 4 * a3 * (F(1, 2) - F(1, 128)) / (a * p)) / (1 - B)
    A = F4 + 24**2 * q / 2 / (24 * (w + q - 1))
    L = 6 * (w + q)
    gap = 4 * (K - A) * (K - KD) - max(0, L - 2 * K) ** 2
    print(
        "alpha B M KD q v J w A L K gap prob",
        *[
            round(float(x), 12)
            for x in [alpha, B, M, KD, q, v, J, w, A, L, K, gap, F(".464") / K]
        ],
    )
    assert KD <= F("15.87") and A <= F("13.07") and L <= F("35.66")
    assert K >= KD >= 3 and K >= A and gap >= 0
    assert (4 * F("4.849") - 9) ** 2 > 108 and 9 / (4 * F("4.849")) > F(".464")
    assert F(".464") / K > F(".02812")
    for name, cost in (("L4", F(".000237")), ("L5", F(".0029")), ("T", 0)):
        success = F(".9927") * (F(".464") / K - cost)
        assert success > F(1, 40)
        print(name, "per-attempt floor", float(success))
    assert F(39, 40) ** 4096 < F(1, 2**149)
