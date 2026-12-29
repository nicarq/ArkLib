from fractions import Fraction as F
from math import comb, log2

assert __debug__
q = 2**32 - 99
rho = F(2**32, q)
D = 2048
initial = list(range(75, 85))
extra = [85, 86, 89, 90, 91, 92]
selected = initial + [85, 89, 90, 91, 92]


def geometry():
    assert pow(q, 4, 16) == 1 and pow(q, 2, 16) != 1 and pow(q, 4, 11) != 1
    assert pow(q, 5, 11) == 1
    pairs = []
    for j in initial + extra:
        assert j % 11 == (j + 11) % 11
        assert 32 <= j and j + 11 < 120 and 195 <= j + 120 and j + 131 < 224
        assert j + 120 < 216 and ((j + 131 < 216) == (j in initial))
        assert (j + 11) // 2 < 60
        assert (j + 120) // 2 >= 97
        assert all(k // 2 != 109 for k in (j, j + 11, j + 120, j + 131))
        if j in extra:
            assert 96 <= j + 11 < 104 and (j + 11) // 8 == 12
            assert 256 <= j + 220 < 1408 and (j + 220) % 55 == j % 55
            for l in range(8):
                assert (j + 11) * 8 + l == 12 * 64 + 8 * (j + 11 - 96) + l
        if j in selected:
            a, b = j + 120, j + 131
            assert 194 <= a < 216
            if b < 220:
                assert b < 218
                pairs.append((a % 22, b % 22))
            else:
                pairs.append((a % 22, -1))
    assert len(pairs) == 15
    component = list(range(23))
    for i, j in pairs:
        assert component[i] != component[j]
        component = [component[i] if k == component[j] else k for k in component]
    assert len({((256 * b - 16768) % 11) for b in range(97, 108)}) == 11
    for w in range(16):
        slots = set()
        for a in range(11):
            for g in range(8):
                x, k = divmod(8 * a + g, 11)
                for h in range(16):
                    assert divmod(2048 * a + 256 * g + 16 * w + h, 256) == (
                        11 * x + k,
                        16 * w + h,
                    )
                    slots.add((x, w, h, k))
        assert len(slots) == 11 * 8 * 16
    print("half-row differences", pairs)


def collision(n):
    assert n % 2 == 0 and n >= 4
    k = 3 * n // 2
    c = sum(
        (-1) ** j * comb(n, j) * comb(n - 1 + k - 4 * j, n - 1)
        for j in range(1 + k // 4)
    )
    return F(c, 4**n)


def bounds():
    rare = F(6, q**6) + F(1, q**8)
    assert rare < F(1, 2**189)
    pair_price = F(4, q**2)
    assert (F(1, q) + F(1, q**3)) ** 2 + F(8, q**4) < pair_price
    large = sum(F(2 * q**d * 2**512, 8 ** (15 * d)) for d in range(128, 256))
    anchor = F(2**512, 8 ** (10 * 256))
    assert rho**D * (large + anchor) < F(1, 2**1000)
    hankel = (
        F(255, q**5)
        + sum(F(4, q ** (3 * r + 1)) for r in range(2, 256))
        + F(1, q ** (5 * 256 - 511))
    )
    assert hankel < F(1, 2**151)
    assert rare + rho**D * (large + anchor) + hankel < F(1, 2**151)
    a = collision(4)
    assert 2 * a < 1
    sums = []
    for d in range(1, 128):
        n = 4 * max(1, 16 // d)
        sums.append(q**d * collision(n) ** (15 * d))
    assert q > 7 * 64 and sum(sums) < F(1, 2**35)
    single = pair_price + rho**D * (2 * a**15 + sum(sums))
    both = pair_price + rho**D * a**30
    print("failure bits", -log2(hankel), -log2(single), -log2(both), -log2(sum(sums)))
    assert single < F(1, 2**33)
    assert both < F(1, 2**61)


if __name__ == "__main__":
    geometry()
    bounds()
