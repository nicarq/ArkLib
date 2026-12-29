from fractions import Fraction as F
from itertools import product

from bitline import limit, q

assert __debug__


def pow2(n):
    return F(2 ** max(n, 0), 2 ** max(0, -n))


def lower(k):
    return 480 if k <= 5 else 350


def cases():
    for a in range(1, 8):
        for b in range(1, 9 - a):
            for x, y in product(range(a + 1), range(b + 1)):
                for exterior in [True, False]:
                    for d in [
                        6556,
                        6646,
                        *[192 * p - 512 + 7 for p in [x, y] if p >= 4],
                    ]:
                        if d < max(lower(a), lower(b)):
                            continue
                        ok = [p < 4 or d > 192 * p - 512 + 7 for p in [x, y]]
                        assert any(ok)

                        def price(p, d=d):
                            return 6144 * p + (limit if p == 0 and d >= 6557 else 2048)

                        costs = []
                        if ok[0]:
                            costs.append(price(x) - (32 * lower(b) if exterior else 0))
                        if ok[1]:
                            costs.append(price(y) - (32 * lower(a) if exterior else 0))
                        if all(ok):
                            costs.append(min(price(x), price(y)))
                        delta = max(1, (max(costs) + 180 + 31) // 32)
                        assert 1 <= delta <= 2048
                        h = sum(ok) * 1024 - delta + 1
                        D = 1024 * (a + b - x - y) + min(d, 6646 if exterior else 2558)
                        margin = 32 * h - 4096 - 4 * D
                        yield margin, (a, b, x, y, exterior, d, ok, h, D, costs)


if __name__ == "__main__":
    n = 2048
    density = F(2**32, q)
    assert density**6646 < 2
    assert 2047 + 9 * 511 == 6646 and 2047 + 511 == 2558
    assert 16768 + 11 * 1024 == 109 * 256 + 128
    assert 29 * 1024 + 64 == 15808 + 109 * 128
    assert 128 + (-(-(50688 + 65536 + 8192 + 2816 + 8192 + 1408) // 2048)) == 195
    start = 153 * 2048 - 128 * 2048 - 50688
    assert start >= 0 and start + 31 * n <= 32 * n
    for i in range(n):
        assert len({(start + i + n * j) // n for j in range(31)}) == 31
    for b in range(4, 10):
        assert [64 * b + j for j in range(4, 12)] == sorted(
            {64 * b + j // 16 for j in range(64, 192)}
        )
        assert 64 * b + 4 >= 256
    packets = [set(range(16768 + 11 * g, 16768 + 11 * g + 11)) for g in range(1024)]
    raw = set(range(109 * 256 + 32, 109 * 256 + 128))
    assert min(len(p & raw) for p in packets if p & raw) == 8
    for j in range(11):
        assert all(
            (8 * j + k) % 11 != 10 or (8 * j + k + 4) % 11 != 10 for k in range(4)
        )
    assert density**n * pow2(6144 * 7 - (64 * 3 - 6) * 256) < pow2(-4000)
    for k in range(1, 8):
        m = 11 - k
        pivots = density**n * F(5, 4) ** n
        count = sum(2 * pow2((64 - 12 * m) * r) for r in range(1, 257))
        assert pivots * count / (q ** (512 - lower(k)) - 1) < pow2(-300)
    assert pow2(3 * n) * F(2, q) ** 256 < pow2(-1000)
    assert 32 * 8 - 1 >= 250
    margin, witness = min(cases())
    assert margin >= 240
    assert (1 - F(1, q)) * density ** (-2048) >= F(1, 2)
    incidence = 3 * pow2(2 - 180)
    image = 6 * 3 * pow2(1 - margin)
    total = (
        pow2(-1136)
        + 4 * pow2(-300)
        + 2 * (pow2(-4000) + pow2(-1000) + pow2(-250) + pow2(-1100))
        + incidence
        + image
    )
    assert total < pow2(-176)
    print(margin, witness)
    print("Six high products of row 29 for native rank sum <=8 below 2^-176")
