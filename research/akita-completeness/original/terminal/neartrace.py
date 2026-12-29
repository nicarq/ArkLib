from fractions import Fraction as F

from jointquad import cos_range, power, root, sin_range, spectrum
from law import exp

assert __debug__


def check():
    h = spectrum(1, 1)
    cost = sum(a * power(464 * min(j * j, 54)) for j, a in enumerate(h))
    cost += 127 * (15 * 28 * power(54 * 70) + (F(6, 15**11) + 28 * power(4 * 464)) / 2)
    cost += 3 * F(".032") * power(464)
    assert cost < F(".32")
    for j in [1, 2]:
        c, d = cos_range(2 * j)
        f, g = sin_range(2 * j)
        a, b = cos_range(32 * j)
        m, n = sin_range(32 * j)
        lo = (F(c, 2 * g) - F(8 * b, m)) / j
        hi = (F(d, 2 * f) - F(8 * a, n)) / j
        assert F(".522") < lo <= hi < F(".528")
    coeff = F("5.224") * power(464)
    err = coeff * F(".006") + 4 * (F(".064") / 15**10 + 28 * power(1840))
    assert coeff * F(".528") < F(".15") and 277 * err < F("1.4")
    assert 128 * F("596.75") < 277**2
    assert F("5779.6") / 224 < F("25.81")
    assert (22 + 16 * F(".32")) / 256 < F(".112")
    assert (F(".32") + 16 * F("25.81")) / 256 < F("1.62")
    assert (root(22) + 16 * root(F("25.81"))) / 256 < F(".34")
    k = 750
    r = F("42.5") / 65536
    u = root(r * k)
    y = root(F(2 * k))
    cross = (F(".30") * k + F("1.4") * y) / 256 + F("1.62")
    slope = (F(".30") + F("1.4") / (y - F(1, 10**12))) / 256
    w = [F("22.5"), F("26.13") + cross, (u + F(".34")) ** 2 + F(".112") + cross]
    d = [0, slope, slope + r * (1 + F(".34") / (u - F(1, 10**12)))]
    p = F(896 * 64 * 13, 8 * 10**12)
    for i in range(3):
        price = p * (2 * sum(w) - w[i])
        rise = p * (2 * sum(d) - d[i])
        assert price < F(".0000082" if i < 2 else ".00000994")
        assert rise * 15900000 < F(".0107")
    v = F(".0058")
    w1, w2, w3, w4 = map(F, [".0068", ".00145", ".00825", ".0055"])
    assert w1 + w2 + w3 + w4 == F(".022")
    assert v * F("8.2") < 7 * w1
    assert v * F("1.74") < 7 * w2
    assert v * F("9.94") < 7 * w3
    q = v * F(".0107") / w4
    assert q * F("33.6") < 1
    mask = 1 + 64 * F("1.01") / exp(q * k, False) / (1 - q * F("33.6")) ** 11
    assert mask < exp(F("2.1"), False)
    price = v * (82 + F("0.00000994") * 286720)
    price += w1 * F("1.158") + (w2 + w3) * 2 + w4 * F("2.1")
    print(float(cost), float(mask), float(price / v))
    assert price < 92 * v


if __name__ == "__main__":
    check()
