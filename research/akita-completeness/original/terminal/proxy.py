from fractions import Fraction as F
from math import comb

from maskaverage import weights

from terminal import Q, explow

assert __debug__

scale = 10**16


def up(x):
    return -(-x.numerator // x.denominator)


def price(d, fac):
    terms = []
    for w in d:
        x = (3 * fac * w) ** 2
        assert x < F(1, 10)
        value = F(1)
        for i in range(6, 0, -1):
            value = 1 + value * x / (2 * i * (2 * i - 1))
        terms.append(up((value + 2 * x**7 / 87178291200) * scale))
    D = [[1] + [0] * 31]
    for t in terms:
        D.append([1] + [D[-1][k] + t * D[-1][k - 1] for k in range(1, 32)])
    count = 2**98
    j = 127
    total = 0
    mult = 1
    for k in range(31, 0, -1):
        if not count:
            break
        while comb(j, k) > count:
            j -= 1
        total += mult * D[j][k]
        count -= comb(j, k)
        mult *= terms[j]
        j -= 1
    assert count == 0
    return F(total, 2**98 * scale**31)


def factor(r):
    def weight(k):
        if k >= 30536:
            return 0
        if k < 12288 and k // 16 % 3 == 2:
            return -17
        return 256

    return F(sum(weight(k) for k in range(1024 * r, 1024 * r + 1024)), 256 * 1024)


if __name__ == "__main__":
    d = weights(True)
    rates = [factor(i) for i in range(30)]
    norm = sum(x * x for x in d) * sum(x * x for x in rates)
    assert norm < F("1.6424")
    total = F(1)
    for x in sorted(set(rates)):
        value = price(d, x)
        total *= value ** rates.count(x)
        print(x, rates.count(x), float(value))
    from math import log

    print(float(norm), log(float(total)))
    assert total * Q < explow(F("1.777"))
