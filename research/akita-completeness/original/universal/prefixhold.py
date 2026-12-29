from math import comb

from jointimage import window

assert __debug__
assert 2**87 <= comb(64, 31) * comb(33, 10)
assert window().isdisjoint(range(512))
q = 2**32 - 99
rows = [
    0,
    3,
    1,
    4,
    5,
    2,
    6,
    9,
    7,
    10,
    8,
    11,
    12,
    15,
    13,
    16,
    14,
    17,
    21,
    18,
    19,
    22,
    20,
    23,
    24,
    27,
    28,
    25,
    26,
    29,
    30,
    33,
]
assert len(set(rows)) == 32 and max(rows) < 34 and 6 * 1500 >= 34 * 256
f = {}


def place(t, c, a):
    i = 2048 * (512 * t + c // 5)
    value = a * 128 ** (c % 5)
    assert 0 <= i < 2**30 and i not in f and 0 < value <= q // 2
    f[i] = value
    assert digits(value, 128, 5) == [a if k == c % 5 else 0 for k in range(5)]


def digits(x, b, n):
    z = []
    for k in range(n):
        x, d = divmod(x + b // 2, b)
        z.append(d - b // 2)
    assert x == 0
    return z


start = 1500
for t in range(1024):
    assert 1408 <= start + t < 2560
    place(t, start + t, 1)
for j, b in enumerate(rows):
    c = (256 * b + j) // 6
    a = 8 ** (j % 2)
    assert 6 * c + j % 2 == 256 * b + j
    assert (6 * c) // 256 == (6 * c + 5) // 256 == b
    assert c < start
    assert a * 2 <= 16 < min(149796, 112347)
    place(j, c, a)
    for m in range(-2, 3):
        assert digits(a * m, 8, 6) == [m if k == j % 2 else 0 for k in range(6)]
assert len(f) == 1056
assert 2 * 2**2 < q
print(
    "legal coefficients",
    len(f),
    "fixed prefix",
    len(rows) * 2048 // 128,
    "ordinary cells",
)
