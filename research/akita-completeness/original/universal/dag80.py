from fractions import Fraction as Fr

from suffix import window

assert __debug__
C = [
    34,
    38,
    51,
    52,
    29,
    30,
    27,
    25,
    13,
    39,
    26,
    50,
    24,
    40,
    53,
    33,
    35,
    41,
    14,
    42,
    36,
    37,
    28,
    49,
    20,
    61,
    62,
    19,
    57,
    44,
    23,
    21,
    43,
    1,
    5,
    15,
    45,
    22,
    2,
    58,
    48,
    18,
    46,
    3,
]
assert len(set(C)) == len(C) == 44
assert all((b - 3 * a) % 64 >= 3 for i, a in enumerate(C) for b in C[: i + 1])
assert {3 * c // 64 for c in range(129, 141)} == {6}
assert {((3 * c + u) // 64) for c in range(129, 141) for u in range(3)} == {6}
assert 5**100 > 2**232
assert Fr(5, 4) ** (187 * 256) < 2**16000
assert 1 - 2048 * 1024 * Fr(99, 2**32) > Fr(1, 2)
assert 4 * 511 + 2 * 255 + 80 * 128 == 12794
S = 12794
for i in range(66, 109):
    T = {c for c in (window(i) | set(range(4, 32))) if c % 64 in C}
    assert len(T) >= (166 if i == 66 else 164)
    assert T.isdisjoint({218, 219, 2 * i, 2 * i + 1} | set(range(129, 141)))
    x = 8 * (256 * i - 16768)
    for c in T:
        assert ((x + 8 * c) // 11) * 11 >= x and (
            (x + 8 * c + 7) // 11 + 1
        ) * 11 <= x + 2048
    if i == 66:
        assert max(sum((x + 8 * c + j) % 11 == 10 for c in T) for j in range(8)) <= 17


def cost(n, p, t):
    R = (n - p) * t - S
    return max(R * 232 // 100, 3 * R - 68 * 17 * t // 100 if n == 166 else 0) - 16000


def check():
    raw = min(cost(164, 109, t) - 32 * t for t in [1024, 2048])
    assert raw >= 200
    for t in range(1, 2049):
        h = 32 * (2 * t - 1)
        a = cost(166, 109, t) - h
        if a >= 200:
            continue
        assert t < 1024
        mismatch = min(
            cost(164, 109, 1024 + t) - h - 32768, cost(164, 109, 2048 - t) - h - 65536
        )
        assert mismatch >= 200, (t, mismatch)
        if cost(166, 67, t) - h < 200:
            last = t
    assert last < 256
    print("raw margin, last possible matched rank", raw, last)
    assert (43 * 2048 * 32 * 4096 * 2) < 2**36
    for r in range(1, 257):
        d = 2044 + 4095 + 60 * 128
        loss = (
            d * r // 128
            if r < 64
            else (2044 + 4095) * r // 256 + 60 * 128
            if r < 128
            else d
        )
        assert 4 * (208 * r - loss) - 128 * r >= 260
    b = lambda j: Fr(1, 1 << j)
    assert 2 * (b(182) + b(164) + b(240)) < b(161)
    assert 1 - 43 * 2048 * Fr(99, 2**32) > Fr(100, 101)


if __name__ == "__main__":
    check()
