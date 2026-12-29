from fractions import Fraction as F

from projection import lg
from signtier import root

assert __debug__
a = F("2.6")
assert 192 * (a - 1 - lg(a)) - lg(F(128)) > 105
assert 2 * 56 * 192 * a * 224 * 10752 / 10**12 < F(".39") ** 2


def cost(u, d, l, t):
    s = F(".000448") * l * 105
    return u + (root(d + t + 2 * root(s * (t + 2 * d)) + 2 * s) + F(".39")) ** 2


for data in ((100, 4, 56, F(".44")), (130, 8, 65, F(".55")), (250, 20, 80, 1)):
    print(data, float(cost(*data)))
