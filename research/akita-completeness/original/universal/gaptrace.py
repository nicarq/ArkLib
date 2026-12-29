from fractions import Fraction as Q
from math import ceil

from rankslope import check, plans, value

assert __debug__
prices = {
    (44, 6): ((905, 995, 1122), (836, 923, 1049)),
    (44, 4): ((1058, 1151, 1314), (957, 1047, 1208)),
    (44, 2): ((1419, 1794, 2130), (1259, 1632, 1968)),
    (16, 6): ((941, 1046, 1215), (870, 973, 1140)),
    (16, 4): ((1095, 1206, 1432), (993, 1100, 1324)),
    (4, 6): ((1019, 1185, 1420), (947, 1109, 1343)),
    (4, 4): ((1176, 1367, 1643), (1071, 1258, 1534)),
    (0, 6): ((1271, 1525, 1794), (1195, 1446, 1715)),
    (0, 4): ((1435, 1728, 2002), (1323, 1616, 1890)),
    (0, 2): ((2263, 2625, 2897), (2102, 2464, 2736)),
}


def rate(n, e, d):
    plan = plans[n, (min(e, 4), e)]
    return [
        value(n, (2,) * d + (e,), k, z) for k, z in zip((0, 7, 23), plan, strict=True)
    ]


def limits(x):
    return tuple(ceil(50 * (x[0] + a)) for a in x)


def main():
    check()
    assert Q(101, 100) * Q(2**32, 2**32 - 99) ** (4 * 2048) < Q(1011, 1000)
    prior = (
        Q(1, 2**140) + Q(1, 2**144) + Q(1024, 2**160) + 48 * Q(101, 100) * Q(1, 2**158)
    )
    assert prior + 144 * Q(1, 2**160) < Q(1, 2**139)
    for (n, e), target in prices.items():
        a, b = rate(n, e, 2), rate(n, e, 3)
        x, y = limits(a), limits([(u + v) / 2 for u, v in zip(a, b, strict=True)])
        print(n, e, x, y, flush=True)
        assert (x, y) == target


if __name__ == "__main__":
    main()
