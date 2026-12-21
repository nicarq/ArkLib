from fractions import Fraction as F
from math import ceil, comb, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def endpoint(k, credit):
    p = credit / 4
    if not 0 < p < 1:
        return F(0)
    m = int(k * p)
    return 4 * comb(k - 1, m) * p ** (m + 1) * (1 - p) ** (k - m)


def convolve(sums, weights):
    nxt = [0] * (len(sums) + 4)
    for i, count in enumerate(sums):
        for j, weight in enumerate(weights):
            nxt[i + j] += count * weight
    return nxt


def check(weights, credit):
    n = sum(weights)
    mu = F(sum(x * w for x, w in enumerate(weights)), n)
    cost = max(mu - credit, 0)
    previous = F(4)
    sums = [1]
    for k in range(1, 13):
        sums = convolve(sums, weights)
        upper = sum(
            count * max(F(x, k) - credit, 0) for x, count in enumerate(sums)
        ) / F(n**k)
        bias = endpoint(k, credit)
        assert cost <= upper <= previous
        assert upper - cost <= bias
        assert 4 * k * bias**2 <= max(credit * (4 - credit), 0)
        if mu == credit and not any(weights[1:4]):
            assert upper - cost == bias
        if k == 2:
            saved = sum(
                a * b * max(0, min(i - credit, credit - j))
                for i, a in enumerate(weights)
                for j, b in enumerate(weights)
            ) / F(n * n)
            assert saved == previous - upper
        previous = upper


def main():
    count = 0
    for j in range(18):
        credit = F(j, 4)
        for high in range(6):
            for mid in range(6 - high):
                check((5 - high - mid, mid, 0, 0, high), credit)
                count += 1
        if j <= 16:
            check((16 - j, 0, 0, 0, j), credit)
            count += 1
    print("laws and credits", count, "batch sizes 1 through 12")
    scale = 512 * 10**9
    alpha = F(3, 5)
    beta = F(37, 25000)
    gap = scale - alpha * 509958579976
    factor = F(1000, 199) * scale / (4 * gap)
    square = 10**18 * factor**2 * beta / (alpha + beta)
    for k in (1, 2, 2**20, 2**22, 2**24, 2**26):
        hi = isqrt(int(square / k)) + 1
        assert (hi - 1) ** 2 * k < square <= hi**2 * k
        print("batch", k, "uniform error in billionths", hi)
    first = ceil(square / 100309**2)
    assert (first - 1) * 100309**2 < square <= first * 100309**2
    print("first batch with uniform error at most 100309 billionths", first)


if __name__ == "__main__":
    main()
