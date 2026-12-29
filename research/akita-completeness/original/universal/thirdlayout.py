import itertools
from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99
rows = [
    (3, 54),
    (7, 68),
    (7, 218),
    (11, 88),
    (15, 204),
    (19, 236),
    (23, 46),
    (59, 250),
    (55, 32),
    (55, 128),
    (58, 32),
    (58, 128),
]
indices = (2, 3, 10)
slots = {(256 * t + c) // 6 for t, c in rows}
assert all((256 * t + c) % 6 == 0 and c + 6 <= 256 for t, c in rows)
assert len(slots) == len(rows) == len({s // 5 for s in slots})
assert all(0 < s // 5 < 512 and 4 * 128 ** (s % 5) < q // 2 for s in slots)
assert 4 * 51 < 112347 and 10 * 31 * 4 < 1911
D = 2048
outer = 256
block = 1022
active = {t for t, c in rows} | {109}
root = slots | set(range((block % 128) * 11, (block % 128 + 1) * 11)) | set(range(32))
start = 2560 * 6 * D + 1024 * 256 * 11
assert divmod((start + block * 11 * D) // D, 256) == (109, 106)
z = [(6 * s * D, 6 * (s + 1) * D) for s in slots]
z.append((start + block * 11 * D, start + (block + 1) * 11 * D))
a = start + 1024 * 11 * D + 256 * 11
z.append((a, a + 11 * D))
b = a + 11 * D
z.append((b + 7 * 256 * 11, b + 8 * 256 * 11))
f = b + 9 * 256 * 11
z.extend((f + k * D + 7 * 256, f + (k + 1) * D) for k in range(32))
v = f + 32 * (D + 256)
z.append((v, v + 128 * 11))
g = v + 2 * 128 * 11
z.append((g, g + 128 * 32))
z.append((g + 2 * 128 * 32, g + 2 * 128 * 32 + 64 * 11))
assert g + 2 * 128 * 32 + 2 * 64 * 11 == 57546368


def cells(c):
    return [
        (t, max(0, l - i), min(D, h - i))
        for l, h in z
        for t in active
        if (i := (256 * t + c) * D) < h and l < i + D
    ]


cols = {j // D % 256 for l, h in z for j in (l, h - 1, *range(l, h, D))}
assert cols == {c for c in range(256) if cells(c)}
breaks = [110 * i // 4 for i in range(5)]
bs = {
    8 * (t - l) + d
    for l, h in itertools.pairwise(breaks)
    for t in active
    if l <= t < h
    for d in range(8)
}
ds = {2 * t + d for t in active for d in range(2)}
used = root | cols | bs | ds | set(range(16))
pivots = {16: 20, 22: 20, 3: 12, 9: 36, 10: 14, 29: 40}
images = [
    (j, k // 10, k % 10)
    for j in (6, 9, 30)
    for k in range(300)
    if (3312 + 8 * k) % 512 == j // 8 * 8
]
addresses = {64 * d + pivots[t] for j, t, d in images}
assert len(addresses) == len(images) == 15 and not addresses & used
assert 120 not in (root | cols | ds) and 120 in bs and 120 == 8 * 15
assert {
    t
    for t in active
    if any(
        l <= t < h and (t - l) * 8 <= 120 < (t - l + 1) * 8
        for l, h in itertools.pairwise(breaks)
    )
} == {15}
assert not active & set(range(27, 55))
Tstart = 256 * 3 * 16 + 110 * 32
Bstart = Tstart + 110 * 128 + 32 + 128 + 64 + 16


def origin(r, k):
    n = r * 1024 + k
    if n < 12288:
        return ("Z", n // 48, n // 16 % 3)
    if n < Tstart:
        return ("O", (n - 12288) // 32)
    if n < Tstart + 110 * 128:
        return ("T", (n - Tstart) // 128)
    if Bstart - 208 <= n < Bstart - 80:
        return ("A", n - Bstart + 208)
    if Bstart <= n < Bstart + 256:
        return ("bitsB", (n - Bstart) // 8, (n - Bstart) % 8 // 2)
    if n >= 3908608 // 128:
        return ("pad",)
    raise AssertionError((r, k, n))


def live(t):
    if t[0] == "Z":
        return t[1] in cols
    if t[0] in ("O", "T"):
        return t[1] in active
    if t[0] == "bitsB":
        return t[2] != 1
    return t[0] != "pad"


for j, t, d in images:
    u = pivots[t]
    for m in range(16):
        v = origin(t, 16 * u + m)
        if t in (16, 22):
            assert v == ("T", 7 if t == 16 else 55)
            assert (t * 1024 + 16 * u + m - Tstart) % 128 == m
        if t in (3, 9, 10):
            c = {3: 68, 9: 204, 10: 218}[t]
            assert v == ("Z", c, 0) and cells(c) == [(15 if t == 9 else 7, 0, D)]
        if t == 29 and m < 2:
            assert v == ("bitsB", 26, 0)
        for _, other, bn in images:
            if bn == d and list(pivots).index(other) < list(pivots).index(t):
                assert not live(origin(other, 16 * u + m))
print("free slots", sorted(addresses))
for i in indices:
    low = [
        origin(t, i + d) for d in (0, 512) for t in range(30) if live(origin(t, i + d))
    ]
    assert sorted(low) == sorted(
        [
            ("Z", c, h)
            for c, h in (
                (106, 2),
                (128, 0),
                (170, 2),
                (192, 0),
                (32, 0),
                (138, 2),
                (160, 0),
                (181, 1),
            )
        ]
    )
    for c in (32, 128):
        assert sorted(cells(c)) == [(55, 0, D), (58, 0, D)]
    for c in (106, 138):
        assert cells(c) == [(109, 0, D)]
    for c in (160, 170, 181):
        assert cells(c) == [(109, 1280, 1536)]
    assert cells(192) == [(109, 0, 256)]
    for d, ts in [(0, [7, 15, 23, 55]), (512, [3, 11, 19, 59])]:
        m = 171 * (3 * i - 1) % 512 + d
        assert [
            c[1] for r in range(30) if (c := origin(r, m))[0] == "T" and live(c)
        ] == ts
        for t in ts:
            a = next(c for z, c in rows if z == t)
            assert a not in root
            assert {z for z, c in rows if c <= a < c + 6} & {
                3,
                7,
                11,
                15,
                19,
                23,
                55,
                59,
            } == {t}
R = {8 * i + k for i in indices for k in range(8)}
k = sum(i - 1 in R for i in R)
support = sum(
    all(
        (16 * t + x) % D // 128 not in indices
        for l in (0, 1280)
        for x in range(l, l + 256)
    )
    for t in range(126)
)
assert k == 22 and support == 42
mass = F(comb(support, 31), 2**98) * F(
    sum(comb(k, j) * comb(126 - k, 31 - j) ** 2 for j in range(k + 1)),
    2 ** (196 + 4 + len(R) - k),
)
assert mass > F(1, 2**88)
exception = 3 * F(1, q**256) + F(2**31, q) ** 256
assert exception < F(1, 2**255)
high = F(3 * 256 * 32, 2**31)
assert high < F(2, 10**5)
assert comb(126, 31) <= 2**98
