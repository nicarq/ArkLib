from fractions import Fraction as F
from math import ceil, factorial, isqrt

from terminal import Q, density, explow, image, layout, mgf, mul, powup, product, wrap


def upper_sqrt(x):
    return F(isqrt(x * Q**2 // 1) + 1, Q)


def etacheck(t, eta):
    even = mgf(t, range(-32, 32, 2))
    odd = mgf(t, range(-31, 32, 2))
    assert abs(even - odd) + 10**196 <= eta * (even + odd - 10**196)


def check(kind, op, price, st, face, H, fee):
    cap = 1457283367
    s = F(st, 10**6)
    h = F(1, 16)
    k = F(1, 40) if kind == "laplace" else F(0)
    t = (1 + (1 + 1 / h) / 4096) * s / (1 - k)
    eta = F(1, 5000)
    assert 1024 * 2 * t < F(1, 4)
    assert 4 * F(1, 4) ** 20 / factorial(20) < F(1, 10**24)
    etacheck(t, eta)
    etacheck(2 * t, eta)
    correction = (1 + eta) ** 48 - 48 * eta + 48 * eta**2
    col = product(
        [
            powup(mgf(t, range(-32, 32)), 32),
            powup(mgf(2 * t, range(-32, 32)), 96),
            ceil(Q * correction),
        ]
    )
    res = powup(col, 128)
    carry = 2 * (1 + h) * cap / 4096
    responseExtra = ceil(Q * wrap**128)
    res = mul(res, responseExtra)
    allpow = 40 if k else 1
    fixed = set()
    if face:
        fixed = set(range(128 * face + 64, 128 * face + 128))
        if face == 4:
            fixed.update([572, 573, 574, 575])
        if face == 5:
            fixed.update([768, 769])
        if face == 6:
            fixed.update([830, 831])
    for j in range(128):
        i = 640 + j if j % 6 != 3 else 768 + j
        if face == 5 and j >= 64:
            i = 512 + j if j % 6 != 5 else 768 + j
        if face == 6 and j >= 62:
            i = 512 + j if j % 6 != 5 else 640 + j
        ki = (i - 560) % 6
        assert i >= 560 and i not in fixed and ki < 5
        if j == 3:
            assert i == 771
        else:
            assert (j - 4) % 128 < (i + 5 - ki - 4) % 128
        assert not (772 <= i < 776)
    if k:
        l = (1 + h) * s / (4096 * k)
        err = F(Q, explow(F(314, 3200) ** 2 / (4 * l * 124)))
        lt = Q
        counts = []
        for j in range(128):
            count = 0
            for r in range(4, 7):
                i = r * 128 + j
                if not (560 <= i < 896) or 770 <= i < 776 or i in fixed:
                    continue
                ki = (i - 560) % 6
                if ki < 5:
                    assert (j - 4) % 128 < (i + 5 - ki - 4) % 128
                    count += 1
            counts.append(count)
        print("face", face, "counts", [counts.count(c) for c in range(4)])
        assert 2 * (13 + F(351, 2**48)) ** 2 < 339
        assert F(1736, 678) > F(5, 2)
        for d in range(1, 4):
            x = 1 + 2 * l * F(4095, 12) * 339 * d
            val = upper_sqrt(1 / x) / x**2 + 256 * d * err
            lt = mul(lt, powup(ceil(Q * val), counts.count(d)))
        main = mul(powup(res, 39), lt)
    else:
        main = res
    factors = [price * Q, powup(ceil(Q * density), 128 * (112 + op))]
    for w, c in [(1, 32), (2, 96)]:
        factors += [powup(image(s * w), (56 + op) * c)]
    lhs = mul(main, powup(product(factors), allpow))
    exponent = allpow * (s * (H - carry) - 96 - F(fee))
    rhs = explow(exponent)
    assert lhs < rhs
    from math import log

    print(
        "slack",
        (log(rhs) - log(lhs)) / allpow + float(fee),
        "res",
        log(main // Q) / allpow + float(s * carry),
    )
    print(
        kind,
        "op",
        op,
        "price",
        price,
        "s",
        st,
        "H",
        H,
        "log slack",
        fee,
        "rest",
        36624205 - H,
    )


if __name__ == "__main__":
    assert __debug__
    layout()
    check("plain", 7, 40, 106, 0, 36624205, "5.4")
    check("plain", 7, 4096, 106, 0, 36624205, ".6")
    for i in [0, 4, 5, 6]:
        check("laplace", 7, 40, 108, i, 36624205, "7.61")
        check("laplace", 7, 40, 106, i, 36624205, "7.52")
    check("laplace", 0, 40, 112, 0, 33800000, "0")
    check("laplace", 0, 4096, 112, 0, 33840000, "0")
    check("laplace", 7, 40, 108, 0, 36624205, "8.23")
    check("laplace", 7, 4096, 108, 0, 36624205, "3.6")
