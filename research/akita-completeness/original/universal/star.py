from fractions import Fraction as Q

assert __debug__
q = 2**32 - 99
cols = []
for r in range(12):
    c = [
        c
        for c in range(255)
        if (48 * c) // 1024 == r
        and (48 * c + 15) // 1024 == r
        and c not in range(129, 141)
    ]
    assert len(c) >= 9
    if r == 6:
        c = c[-9:]
    pos = []
    for j in c[:9]:
        b = next(t for t in range(66, 109) if not (256 * t + j - 16768) % 11)
        p = 256 * b + j
        assert 16768 <= p < p + 1 < 28032 and p not in pos
        pos.append(p)
        assert (48 * j) % 16 == 0
    cols.append(c[:9])
assert cols[6] == list(range(141, 150))


def star(n, x):
    return {x} | {x ^ 2**i for i in range(n)}


assert star(4, 0).isdisjoint(star(4, 15))
assert (2 * 105) ** 4 < q
assert (4 * 2 ** (-12)) == 2 ** (-10)
for r in range(16, 24):
    parts = {}
    for j in range(1024):
        a = (1024 * r + j - 15808) // 128
        parts.setdefault(a, []).append(j)
    assert min(parts) >= 0 and max(parts) < 110
    assert all(len(v) >= 64 and v[0] % 64 == 0 for v in parts.values())
    assert all(i < 65 for i in parts) or r == 23
    assert r != 23 or 66 in parts
cent = [0, 7, 25, 30, 42, 45, 51, 52]
assert len(set().union(*(star(6, i) for i in cent))) == 56
assert sum(1 for a in range(64) if a.bit_count() <= 1) == 7
a = Q(2**32, q)
assert 2 * 99 * 2048 * 1024 < 2**32
fail = (
    Q(1, 2**182)
    + Q(1, 2**15980)
    + 2 * 12 * 8 * Q(101, 100) * Q(1, 2**180)
    + 2 * 8 * 8 * 9 * (Q(2**6, 16**12)) ** 8
)
assert fail < Q(1, 2**171)
print("rank loss /2^-171", float(fail * 2**171))
assert 29 * 1024 + 192 == 29888
for r, j in [(14, 78), (15, 98)]:
    a = 12288 + 32 * j - 1024 * r
    assert 0 <= a <= 960 and a % 64 == 0
assert fail + 4 * Q(1, 2**178) + 12 * 8 * (Q(2**6, 16**12)) ** 8 < Q(1, 2**171)
