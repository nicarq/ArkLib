from math import log

from all4 import TABLE, rare, row
from e4 import bigexp
from rare4 import pos

from terminal import F, Q

assert __debug__


def prebits(limits):
    total = pos(F(-101))
    for data in TABLE:
        base, ratio = row(*data)
        j = data[-1]
        t = ratio * F([97, 94, 90, 84][j], 10**9)
        correction = 1 / (1 - 2 * t * F(1, 4) * 4 * 31 * 31)
        q = ratio * correction
        assert q <= 1
        price = t * ((correction - 1) * 603000000 + correction * F(192 * 12152, 4))
        total += pos(base + price + q * F(limits[j]))
        print(data, "charge", float(price), "ratio", float(q))
    return total


if __name__ == "__main__":
    rare()
    total = prebits(["8.8", "7.75", "5.9", "4"])
    print("overall", log(Q) - log(total))
    assert total * bigexp(F("96.25")) < Q**2
