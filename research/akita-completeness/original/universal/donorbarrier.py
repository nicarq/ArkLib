from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial

assert __debug__
q = 2**32 - 99
degree = 2048
width = 128
cells = 1024
row = width * cells
raw = 15808
bits = 4 * row
assert 1024 * 512 * degree == 2**30
assert 12 * cells == 256 * 3 * 16
assert raw == 12 * cells + 110 * 32
assert raw + 128 * 110 == 29888
assert 29888 + sum([32, 128, 64, 16, 256, 64, 8, 8, 32, 32, 4, 4]) == 30536
assert 30536 + 184 == 30 * cells
assert 6 * 2560 == 60 * 256
assert 15360 + 1024 * 11 // 8 == 16768
assert 16768 + 1024 * 11 == 109 * 256 + 128
assert 28032 + (57546368 - 28032 * degree + degree - 1) // degree == 28099
assert 109 * 256 + 117 == 16768 + 11 * 1023
assert 2**87 <= comb(64, 31) * comb(33, 10)
assert 2**98 <= comb(128, 31)


def digits(b, n, value):
    for _ in range(n):
        digit = (value + b // 2) % b - b // 2
        yield digit
        value = (value - digit) // b
    assert value == 0


def dense():
    c = sum(128**i for i in range(5))
    assert c < q // 2 and list(digits(128, 5, c)) == [1] * 5
    assert 2 * 1024 * 51 + 1 < 2**17
    assert 2 * 1024 * 2 + 1 < 2**13
    assert len({256 * r % 6 for r in range(60)}) == 3
    assert 1024 % 8 == 0 and 1024 % 128 == 0
    assert all(15360 <= 256 * r and 256 * (r + 1) <= 16768 for r in range(60, 65))
    assert all(16768 <= 256 * r and 256 * (r + 1) <= 28032 for r in range(66, 109))
    assert 2048 * 128 * 11 == 11264 * 256
    assert {256 * r % 11 for r in range(66, 109)} == set(range(11))
    compression = 2 * (255 + 127)
    root = 2048 + 2047 + 2 * 511 + compression
    one = 16 * degree + 2047 + 5 * 511 + compression
    n = 17 * degree + 13 * 64 + 110 * 129 + 26 * 128 + 32 * (root + one)
    assert n == 1461646
    assert n + 15 * 3 * cells + 65000 < 3 * bits
    assert 30 * cells < 2**15
    print("dense", c, n, 3 * bits - n - 15 * 3 * cells)


def sparse():
    assert 2048 * 512 * 1023 + 1 < 2**30
    assert list(digits(128, 5, 1)) == [1, 0, 0, 0, 0]
    for v in range(-2, 3):
        assert list(digits(8, 6, v)) == [v] + [0] * 5
    assert 32 * 63 + 1 < degree
    slices = [range(j * 110 // 4, (j + 1) * 110 // 4) for j in range(4)]
    assert [i for i, s in enumerate(slices) if 0 in s or 109 in s] == [0, 3]
    root = 2048 + 511 + (255 + 127)
    one = 2048 + 2047 + 3 * 511 + 2 * (255 + 127)
    n = 128 + 2 * 129 + 26 * 128 + 32 * (root + one)
    assert n == 302370
    assert bits - n - 15 * cells > 206000
    assert n + 30 * 129 == 306240
    assert 3 * row - n - 30 * 129 == 86976
    print("sparse", n, bits - n - 15 * cells, 3 * row - n - 30 * 129)


def coordinates():
    for r in range(12):
        h = [k for k in range(r * cells, (r + 1) * cells) if k // 16 % 3 == 2]
        assert len(h) >= 3
        assert any(
            r * cells <= 48 * t and 48 * (t + 1) <= (r + 1) * cells for t in range(256)
        )
    for r, t in enumerate((0, 32, 66, 96), 12):
        assert r * cells <= 12288 + 32 * t and 12288 + 32 * (t + 1) <= (r + 1) * cells
    for r in range(16, 30):
        assert any(
            (k - raw) // 128 in (*range(65), *range(66, 109))
            for k in range(r * cells, (r + 1) * cells)
        )
    for r in range(12, 16):
        lo, hi, stride = (0, 60, 3) if r < 14 else (66, 109, 11)
        assert any(
            r * cells <= 12288 + 32 * t
            and 12288 + 32 * (t + stride + 1) <= (r + 1) * cells
            for t in range(lo, hi - stride)
        )
    for r in range(16, 23):
        assert any(
            r * cells <= raw + 128 * t and raw + 128 * (t + 4) <= (r + 1) * cells
            for t in range(57)
        )
    for r in range(23, 29):
        t = next(
            t
            for t in range(66, 109)
            if r * cells <= raw + 128 * t and raw + 128 * (t + 1) <= (r + 1) * cells
        )
        other = t + 11 if t + 11 < 109 else t - 11
        assert 66 <= other < 109
        assert not r * cells <= raw + 128 * other < (r + 1) * cells
    for r, s in combinations(range(23, 29), 2):
        for i in (r, s):
            assert 60 <= (i * cells - raw) // 128
            assert (i + 1) * cells <= raw + 109 * 128
        assert 2 * bits - 13 * 32 * degree >= 196608
    assert 29 * cells <= 30536 and 30536 + 1 <= 30 * cells
    assert 16 * cells >= raw and 22 * cells <= raw + 128 * 60
    assert 3 * cells % (3 * 128) == 0


def prices():
    v = 110 * 31 * 4**2
    t = F(1400**2, 2 * v)
    assert 256 * 6 - 136 == 1400
    assert 256 * (-5) - 137 == -1417
    failure = 2 * 12 * 3 * width / sum(t**j / factorial(j) for j in range(100))
    assert failure < F(1, 6000)
    assert F(11, 16) ** (3 * width) < F(1, 2**207)
    assert 30 * 2 * F(1, 2**207) < F(1, 2**201)
    activity = (
        F(1, 2**128)
        + F(1, q**degree)
        + F(12, 2**129)
        + F(4 * 12, q**4)
        + F(14, 16**128) * F(2**32, q) ** degree
        + F(1, 2**320)
    )
    assert activity < F(1, 10**8)
    assert 1 - activity - F(33, 10000) - F(1, 6000) - F(1, 10**8) - F(48, 10000) > F(
        99, 100
    )
    print("price", float(failure))


if __name__ == "__main__":
    dense()
    sparse()
    coordinates()
    prices()
