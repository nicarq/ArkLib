from fractions import Fraction as F
from math import ceil, comb, isqrt

import sys
import reserve as r

sys.path.insert(0, str(r.ROOT))
from signed.control import distribution


def cumulants(prices, counts):
    m = sum(counts)
    moments = [F(1)]
    values = [F(0)]
    for k in range(1, 7):
        moments.append(F(sum(n * x**k for n, x in zip(counts, prices, strict=True)), m))
        values.append(
            moments[k]
            - sum(comb(k - 1, j - 1) * values[j] * moments[k - j] for j in range(1, k))
        )
    return values


def physical_groups():
    groups = [[] for _ in range(39)]
    for block in range(30):
        for row in range(10):
            k = block if block < 29 else 29 + row
            for digit in range(8):
                j = (240 + 80 * block + 8 * row + digit) % 512
                groups[k].append(sum(j >= b for b in (80, 240, 272)))
    assert [len(g) for g in groups] == [80] * 29 + [8] * 10
    return groups


def main():

    counts = distribution(128)
    sites = [cumulants(p, counts) for p in r.q.P]
    terms = []
    mu = F(0)
    for cells in physical_groups():
        v = [sum(sites[i][k] for i in cells) for k in range(7)]
        mu += v[1]
        v[1] = 0
        values = [F(1)]
        for k in range(1, 7):
            values.append(
                sum(comb(k - 1, j - 1) * v[j] * values[k - j] for j in range(1, k + 1))
            )
        s = 1 + isqrt(ceil(v[2]))
        assert r.group(tuple(sorted(cells))) == (s, values)
        terms.append((s, values))

    total = sum(s for s, _ in terms)
    alpha = F(3, 5)
    beta = F(37, 25000) * F(200, 199)
    maximum = 512 * 10**9
    gap = maximum - alpha * mu
    original = maximum - alpha * 509958579976
    assert 5 * gap <= 5 * original * F(21, 20)
    assert gap > original
    x = F(4, 5)
    assert 1 - (1 - x) * original / gap > x
    print("Rejected an unadjusted guard of 4/5 on the original center")
    coeff = alpha / gap
    value = F(0)
    for weight, y in terms:
        w = F(weight, total)
        bound = F(0)
        for k in range(6, 0, -1):
            bound = (bound + (5 if k == 6 else 1) * y[k]) * coeff / w
        assert bound >= 0
        value += w * beta * (mu + maximum * bound / alpha) / gap
    ref = value * F(1003321, 10**6)
    assert F(3704841, 10**9) < ref < F(3704842, 10**9) - F(34, 10**15)
    assert (F(2167, 7900) ** 24 + F(1, 2**59) + F(1, 2**2000) + F(1, 2**490)) < F(
        34, 10**15
    )
    print("Matched central moments of orders one to six for", len(terms), "groups")
    print("Independent fee in 10^-16 units", ceil(ref * 10**16))


if __name__ == "__main__":
    main()
