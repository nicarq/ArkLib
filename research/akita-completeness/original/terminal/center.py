import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import P, cos_range, root_up, sin_range
from maskaverage import B, G, q

assert __debug__


def sqrt(x):
    return F(root_up(ceil(x * P**2)), P)


def groups(c):
    for b in range(66, 109):
        u = (b * 256 + c - 16768) * 8 % 11
        yield list(range(u, min(11, u + 8)))
        if u + 8 > 11:
            yield list(range(u + 8 - 11))


def screen():
    a = F(12, 5)
    d = 1 + F(".246") * (a - 1)
    price = []
    for c in range(11):
        value = F(1)
        for g in groups(c):
            value *= (
                sum(
                    (7 * 8**j if j >= 0 else 1) * d ** sum(p >= j for p in g)
                    for j in range(-1, 10)
                )
                / 8**10
            )
        price.append(value)
    loss = 2048 * 256 * max(price) ** 16 / a**514
    assert loss * F("1.06") < F(1, 2**154)
    assert 43 * 31 - 513 == 820
    assert (1 - F(99, q) * 2**21 / F(256)) ** -256 < F("1.05")
    print("loss", float(loss))


def char(k):
    x = F(1)
    for h in [2, 4, 8]:
        lo, hi = cos_range(k * h)
        x *= F(max(-lo, hi), P)
    return x


def grid():
    assert char(1) ** 820 < F(".274")
    assert char(2) ** 820 < F(".0056")
    assert max(char(k) for k in range(3, 129)) ** 820 < F(".000009")
    assert max(char(k) for k in range(4, 129)) ** 820 < F(".000000001")
    return [F(".274"), F(".0056"), F(".000009")] + [F(".000000001")] * 125


def charge(a, b, h, powers=None, raw=F(44 * 31 * 21, 4)):
    a = F(a) - F(h, 256)
    b = F(b) - F(h, 16)
    coeff = [abs(x) * k / 2 for x in (a, b) for k in (1, 2, 4, 8)]
    v = sum(x * x for x in coeff)
    u = v
    for k, p in enumerate(grid() if powers is None else powers, 1):
        j = 7 - ((k & -k).bit_length() - 1)
        slope = sum(
            x * F(sin_range(k * 2 ** (i + 1))[1], P)
            for i, x in enumerate(coeff)
            if i != j and k == 1
        )
        factor = F(1)
        for i in range(8):
            if i != j:
                lo, hi = cos_range(k * 2 ** (i + 1))
                factor *= F(max(-lo, hi), P)
        d = coeff[j]
        rem = min(v, d * slope + factor * d * d / 2) if k == 1 else v
        u += 4 * p * rem
    return (sqrt(u) + h * sqrt(raw) / 256) ** 2


if __name__ == "__main__":
    screen()
    for a, b, h in [(1, 1, 1), (1, 1, 0), (1, 0, 0), (0, 1, 1), (0, 0, 1)]:
        print(a, b, h, float(charge(a, b, h)))
    assert charge(1, 1, 1) < 61
    assert charge(1, 1, 0) + charge(0, 0, 1) < 61
    assert charge(1, 0, 0) + charge(0, 1, 1) < 61
    n = [set() for _ in range(12)]
    for c in range(256):
        if 129 <= c <= 140:
            continue
        for h in range(3):
            n[(3 * c + h) // 64].add(c)
    print(list(map(len, n)))
    scale = F(31 * 61, 64**2 * 16)
    op = scale * max(map(len, n)) * 16 * 128 * B
    tr = scale * sum(map(len, n)) * 16 * 224 * B
    print(float(op), float(tr))
    for a in [1, 2, 3, 4, 6, 8]:
        t = G * a
        den = 1 - 2 * t * op
        print(a, float(t * tr / den), float(t / den))

    assert op < F(".002287") and tr < F(".045841")
    for a, b, c, e in [
        (1, ".0545", "1.188", ".0571"),
        (2, ".1095", "2.389", ".1147"),
        (3, ".1652", "3.603", ".1730"),
        (4, ".2214", "4.830", ".2320"),
        (6, ".3358", "7.325", None),
        (8, ".4528", "9.877", None),
    ]:
        t = a * G
        den = 1 - 2 * t * op
        assert den > 0 and t * tr / den <= F(b) and t / den <= F(c)
        if e:
            assert t * tr * 22 / 21 / den <= F(e)
