from fractions import Fraction as F
from math import ceil, comb

q = 2**32 - 99
assert q % 8 == 5 and 2 * 2048**2 < q
assert 4097**64 < 2**769 and 9 * 7 <= 69
indices = range(1024)
pos = lambda i: 16768 + 11 * i
cells = [
    [(i, u) for i in indices for u in range(11) if (pos(i) + u) % 256 == c]
    for c in range(256)
]
assert all(len({i for i, u in slots}) == len(slots) == 44 for slots in cells)
whole = [
    {i for i in indices if pos(i) // 256 == (pos(i) + 10) // 256 == r}
    for r in range(65, 110)
]
top = [
    {
        i
        for c in range(256)
        if 1024 * b <= 48 * c and 48 * c + 15 < 1024 * (b + 1)
        for i, u in cells[c]
        if 8 * u % 11 <= 2
    }
    for b in range(12)
]
five = [
    {
        i
        for i in indices
        if any(
            sum(
                t // 256 == r
                and (32 if 6 <= b <= 9 else 0) <= 3 * (t % 256) - 64 * b <= 62
                for t in range(pos(i), pos(i) + 11)
            )
            >= 5
            for r in {pos(i) // 256, (pos(i) + 10) // 256}
            if r < 109
        )
    }
    for b in range(12)
]
print(
    "Min whole endpoint, interior, no top, five",
    min(len(whole[j]) for j in (0, -1)),
    min(map(len, whole[1:-1])),
    min(map(len, top)),
    min(map(len, five)),
)
for a in range(4):
    s = {i for i in indices if i % 4 == a}
    print(
        "residue, min h, whole, no top, five",
        a,
        min(sum(i in s for i, u in slots) for slots in cells),
        *(min(len(s & x) for x in groups) for groups in (whole, top, five)),
    )
for b in range(23, 29):
    start = 8 * b - 124
    assert max(66, start) <= start + 8 <= 108
for a in range(10):
    avoid = {64 * a + l for l in (12, 13, 26, *range(43, 53))}
    assert any(not {2 * r, 2 * r + 1} & avoid for r in range(66, 109))
assert 88 * 59 >= 8 * 640 and 88 * 128 == 8 * 1408
for r in range(8):
    K = range(59, 128)
    assert sum(k % 8 != r for k in K) >= 60
    assert all(sum(k % 8 != r and k % 4 != a for k in K) >= 42 for a in range(4))
for t in (1, 2):
    n = t + 1
    ex = sum(F(comb(44, i) * t**i, n**44) for i in range(8)) * 256 + sum(
        F(1, n ** len(x)) for x in whole + top + five
    )
    rank = 8 * ((2 ** (8 * t) - 1) * 2**t * F(t, n) ** 60 + (2**t - 1) * F(t, n) ** 69)
    print(
        "t, excluded ppm placement, rank, total",
        t,
        *(ceil(x * 10**6) for x in (ex, rank, ex + rank)),
    )
assert 8 * (F(510, 2**42) + F(1, 2**69)) < F(1, 2**30)
assert 3**18 < q
assert (1 << 32) - 230 * 2048 * 7 * 99 > 1 << 31
for t in range(1, 8):
    pivot_threshold = 512
    bits_per_pivot = 7 * 920
    hankel_rank_bits = bits_per_pivot - 64 - 3 - 769 * t
    unrestricted_bits = (
        bits_per_pivot * pivot_threshold - 32 * 2048 * (t + 1) - 1 - 769 * t
    )
    assert unrestricted_bits >= hankel_rank_bits
    print("remote tuple t, fraction below 2^-", t, hankel_rank_bits - 1)
ppb = 10**9
for h, B in [
    (8, 3789566),
    (10, 3261110),
    (12, 3107744),
    (16, 2973806),
    ("all", 1988606),
]:
    for omit, Y, scale, extra in [
        (False, 540939, 382, 0),
        (True, 614555, 445, 0),
        (True, 614555, 445, 701),
    ]:
        X = 1 + ceil(F(scale * (B - 1), 1000))
        bound = 2307 + F(200, 199) * (F(ppb, 65536) + Y + X + extra)
        print("h, omit, extra, X, H3 ppb", h, omit, extra, X, ceil(bound))
