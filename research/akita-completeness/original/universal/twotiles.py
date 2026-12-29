from fractions import Fraction as F
from math import comb

import tilejoint as tj

assert __debug__

E = tj.products([26, 27])
D = {151, 152, *range(184, 195)} - {191}
rows = range(66, 109)
small = {i: tj.raw_window(E, i) - D for i in rows}
large = {
    i: small[i]
    | {64 * b + j for b in range(2) for j in range(3, 39) if 64 * b + j >= 16}
    for i in rows
}
joint = (66, 67, 68, 69, 71, 72, 73, 74, 93, 94, 96)
a = tj.PRELIM + 2047 + 4 * 128
assert a == 4858 and D.isdisjoint(range(128, 150))


def window():
    assert {(6, 0), (6, 1), (25, 2), (25, 3)} == E
    assert {i for i in rows if small[i] == small[66]} == set(joint)
    assert len(small[66]) == 141
    assert set(range(3, 39)) == {j for j in range(64) if 129 <= (384 + j) // 3 < 141}
    for i in rows:
        w = large[i]
        u = (256 * i - 16768) * 8

        def words(c, u=u):
            return {(u + 8 * c + k) // 11 for k in range(8)}

        assert w <= tj.window(i) | set(range(16, 32))
        assert all(u <= 11 * t and 11 * t + 11 <= u + 2048 for c in w for t in words(c))
        assert all(words(c).isdisjoint(words(v)) for c in w for v in range(128, 150))


def rank(p, x):
    loss = a * x // 128 if x < 64 else (a - 256) * x // 128 + 256 if x < 128 else a
    return p * x - loss


def margin(p, x, m):
    r = rank(p, x) - m
    return max(2 * r, (8 * r - 44 * x) // 3) - 32 * (2 * x - 1)


def rising():
    p = min(map(len, large.values())) - 109
    t = max(map(len, small.values())) - 67
    assert (p, t) == (88, 75)
    wide = min(
        2 * (p * x - a - 10303) - 32 * (2 * x - 1 + 2047) for x in range(1024, 2049)
    )
    assert wide >= 18894 and 2 * (p * 1024 - a - 10303) - 32 * (1024 + 2047) > wide
    thin = min(margin(t, x, 0) for x in range(9, 1024))
    assert thin >= 214
    for s in (2, 3):
        W, B = tj.slice_window(E, s)
        assert not B and len(W) == (92 if s == 2 else 196)
        for order in range(1, 257):
            need = 32 * order + 64
            m = min(rank(8 * (len(W) - 67), order), 2047 + need)
            assert need <= m <= 10303
            first = m - need + 1
            if first < 1024:
                low = min(margin(t, x, m) for x in range(first, 1024))
                assert low - 32 * (order + 1) >= 584


def supports(k):
    v = [1]
    for _ in joint:
        u = [0] * (len(v) + 31)
        for r, b in enumerate(v):
            for j in range(32):
                u[r + j] += b * comb(60, j) * comb(68, 31 - j)
        v = u
    return F(141 * sum(v[:k]), 2 ** (98 * len(joint)))


def price(j):
    z = 7 * j // 2
    c = sum(
        (-1) ** k * comb(j, k) * comb(z - 8 * k + j - 1, j - 1)
        for k in range(z // 8 + 1)
    )
    return F(c, 8**j) * (1 + F(1, 4 * 8**3)) ** j


def tight():
    assert len(joint) == 11
    for c in small[66]:
        for i in joint:
            base = 8 * (256 * i - 16768 + c)
            assert sum((base + k) % 11 <= 6 for k in range(8)) >= 4
    for x in range(1, 9):
        used = set()
        for j in range(16, 256, 16):
            center = 255 - j
            slots = set(range(center - x + 1, center + x + 1))
            assert slots <= set(range(256)) and not slots & used
            used |= slots

    def smallprice(j):
        t = price(j)
        return sum(4 * 2 ** (32 * (2 * x - 1)) * t ** rank(74, x) for x in range(1, 9))

    return supports(24) + supports(64) * smallprice(24) + smallprice(64)


def check():
    window()
    rising()
    each = 43 * 2048 * 16
    one = tight()
    two = F(each, 2**214)
    sketch = F(2 * 256 * 2 * each, 2**584)
    late = F(256 * 16, 2**256)
    prior = F(1, 2**172)
    total = 2 * (prior + 3 * (one + two + sketch + late))
    assert total < F(1, 2**149)
    print("Two tiles", float(total * 2**149))


if __name__ == "__main__":
    check()
