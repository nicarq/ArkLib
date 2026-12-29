from fractions import Fraction as F

from extraction import q
from free import budget, ordinary

assert __debug__

if __name__ == "__main__":
    ordinary()
    budget()
    assert 15360 == 12288 + 32 * 96
    assert 15360 + 416 == 12288 + 32 * 109
    assert 15360 + 448 == 15808
    assert 4 * 128 < 1024 - 448 <= 5 * 128
    assert 2 * (768 * 8 - 511) - 32 * 9 > 10000
    loss = 511 + 2 * 255 + 2 * 63 + 5 * 2048
    assert loss == 11387
    assert 416 * 64 - loss == 15237
    assert F(2**32, q) ** (13 * 512) < F(101, 100)
    assert 4 * 15237 - 32 * 1280 > 19000
    assert F(1, 2**10000) + 2 * (F(1, 2**178) + F(2, 2**19000)) < F(1, 2**176)
    print("row 15 ten jointly, rank failure < 2^-176")
