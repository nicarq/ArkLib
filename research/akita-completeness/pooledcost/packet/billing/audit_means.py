import json
from fractions import Fraction as Q
from math import ceil, comb

assert __debug__


def data(name):
    with open(name + ".json") as f:
        return json.load(f)


def price():
    coarse = {n: dict(x)[0] for n, b, x in data("low-fine")}
    fine = {(n, j): dict(x)[0] for n, j, x in data("low-sectors")}
    assert len(fine) == 8256 and len(coarse) == 129
    rules = data("mean-rules")
    expected = data("exact") + data("edge-grid")
    assert len(rules) == len(expected) == 35
    scale = 64**12
    values = []
    for (z, k, q), mom in zip(rules, expected, strict=True):
        assert len(mom) == 15 and Q(mom[0]) == 1 and len(q) == 14 and min(q) >= 0
        mean = Q(k, scale) + sum(c * Q(a) for a, c in zip(mom[1:], q, strict=True))
        assert z == ceil(mean)
        attained = False
        for n in range(129):
            p = 0
            for i in range(12, 0, -1):
                p = (p + q[i - 1] * scale) * (64 - n) // 64
            for j in range(129 - n):
                y = 128 - n - 2 * j
                v = (k + p) + (q[12] * 128 * y + q[13] * y**2) * (scale // 128**2)
                bound = scale * (min(coarse[n], fine[n, j]) if j else coarse[n])
                assert v >= bound
                if v == bound:
                    attained = True
        assert attained
        values.append(z)
    sums = [Q(sum(values[:16]), 16), *values[16:19], Q(sum(values[19:]), 16)]
    gains = [14336 - ceil(Q(y, 10**6)) for y in sums]
    assert gains == data("mean-gains")
    print("mean rows", len(rules), "pair tests", len(rules) * 8385, "gains", gains)


def charge():
    e = Q(1, 2**41) + 2 * Q(comb(64, 3), 2**35)
    a = Q(1441 * 1442, 2**30) + Q(1, 2**25)
    assert 16 * (3582 + 4204 + 4205) == 191856
    gain = 7549488
    cost = 1024 * 14336 - gain
    p0 = 1 - Q(420623, 10**9)
    p1 = 1 - Q(17272, 10**14)
    assert 1 / p0 <= Q(1000421, 10**6)
    assert 1 / p1 <= Q(5000000001, 5000000000)
    low = (cost + (e * gain + a * 191856) / p0) / p1
    middle = Q(9833414917 * 1024, 2 * 10**6)
    assert ceil(low) == 7130966 and ceil(middle) == 5034709
    print("separate and joint ceilings", ceil(low), ceil(middle), ceil(low + middle))


if __name__ == "__main__":
    price()
    charge()
