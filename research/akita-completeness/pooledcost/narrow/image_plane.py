from fractions import Fraction as F
from math import ceil

coefficients = (
    (364449842473, 114127452044, 15042460219, 1007761968, 32328084),
    (212966067335, 59505508419, 7260410543, 458190698, 21983534),
    (156343692543, 56055983181, 8711112934, 707806167, 34233712),
    (150011867241, 54080190891, 8468750757, 692213209, 34361309),
)
centers = (379401844, 220199474, 165055335, 158484524)
den = 1000 * 400**4


def pi(b, x):
    return (
        sum(k * x**j * 400 ** (4 - j) for j, k in enumerate(coefficients[b]))
        - centers[b] * den
    )


def majorant(b, v=157352):
    vals = [(x * x, max(0, pi(b, x))) for x in range(-4816, 9521)]

    def test(r):
        a = max(y - den * r * x for x, y in vals)
        return ceil(F(a, den)) + r * v, r, ceil(F(a, den))

    l, h = 0, 5000
    while l + 1 < h:
        r = (l + h) // 2
        if test(r + 1) < test(r):
            l = r
        else:
            h = r
    return min(test(l), test(h))


if __name__ == "__main__":
    for v in [157352, 220000, 260000, 300000, 315000, 400000, 440000, 550000]:
        print(v, [majorant(b, v) for b in range(4)])
