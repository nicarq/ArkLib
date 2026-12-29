from fractions import Fraction as F

from band import span
from ten import ten

assert __debug__

if __name__ == "__main__":
    ten()
    assert span(range(65, 69)) == set(range(82))
    assert all(
        (23 * 1024 + j - 15808) // 128 == (60 + (j + 64) // 128) for j in range(1024)
    )
    assert 60 + (704 + 64) // 128 == 66 and 60 + (1023 + 64) // 128 == 68
    m = 256 - 82 - 8
    L = 9 * 1024 + 5175
    r = m * 1024 - L
    assert (16 * r - 2 * m * 256) // 3 - 32768 * 11 - 6 * 65536 >= 47800
    assert 4 * 128 * 320 == 163840
    assert F(24, 2**47800) + F(2, 2**81920) < F(1, 2**20700)
    assert F(12, 2**47800) + F(2, 2**20700) < F(1, 2**20697)
    print("row 23, local deficit 10, TV <2^-217")
