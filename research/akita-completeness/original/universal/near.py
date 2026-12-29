from fractions import Fraction as F
from math import comb

from extraction import q
from hole import c
from suffix import checkwindows, window

assert __debug__


def verify():
    checkwindows()

    def p(n):
        return F(1, 2**n)

    assert 2 * (8 * (1152 - 22 - 1024) - 4606 // 256) - 32 * 9 > 1300
    assert 2 * (8 * (1152 - 22 - 1024) * 128 - 4606) - 32 * 9 * 128 > 1300
    assert (256 * 11 + 2048 * 11 + 2048 * 11) // 2048 + 128 == 151
    assert (256 * 11 + 2048 * 22 + 256 * 11) // 2048 + 128 == 152
    assert (256 * 11 + 2048 * 22 + 256 * 11 + 2048 * 32) // 2048 + 128 == 184
    assert (
        256 * 11
        + 2048 * 22
        + 256 * 11
        + 2048 * 32
        + 256 * 32
        + 128 * 22
        + 128 * 64
        + 64 * 22
    ) // 2048 + 128 == 194
    lose = set(range(151, 153)) | set(range(184, 195))
    A = window(66) - lose
    assert len(A) == 195
    assert (
        max(
            sum((8 * (256 * 66 - 16768 + j) + h) % 11 == 10 for j in A)
            for h in range(8)
        )
        <= 19
    )
    assert min(len(window(t) - lose) for t in range(67, 109)) >= 193
    assert len(window(65) - lose) >= 98
    x = 8 * (256 * 109 - 16768)
    for i in range(32, 128):
        assert (
            i not in lose
            and (x + 8 * i) // 11 * 11 >= x
            and ((x + 8 * i + 7) // 11 + 1) * 11 <= 8 * 11264
        )
    assert 2 * 1024 * 2048 * 99 < 2**32
    assert comb(128, 31) >= 2**98
    candidates = []
    for e in range(13):
        for j in [0, 1, 2]:
            for w in range(5, 16):
                a = 24 - e - 8 * j - w
                if a < 0:
                    continue
                cap = min(2558, 256 * (w + 1) - 1 - 1533)
                candidates.append((e, j, cap, a))
    one = 10**9
    anchor = [10**9] * 2049
    late = [10**9] * 257
    for e, j, L, a in candidates:
        d = 1533 + L
        m = min(98 - 65, 96 - 66, 193 - 108) - e - 8 * j
        one = min(one, (16 * (m * 1024 - d - a) - 2 * m * 256) // 3 - 32768)
        for r in range(1, 2049):
            R = (86 - e - 8 * j) * r - (d * r // 256 if r < 128 else d) - a
            if r == 1:
                assert R >= 62
            anchor[r] = min(
                anchor[r], max(2 * R, (8 * R - 2 * 19 * r) // 3) - 32 * (2 * r - 1)
            )
        for r in range(1, 257):
            D = d + 4095
            R = 8 * (26 - e) * r - (D * r // 256 if r < 128 else D) - a
            late[r] = min(late[r], 4 * R - 32 * 4 * r)
    print("minimum net", one, min(anchor[2:]), min(late[1:]))
    assert one > 1000
    high = sum(4 * p(min(x, 1000)) for x in anchor[2:])
    low = (q - 1) * c(32) ** 62
    endpoint = 2 * sum(
        min(F(1), F(comb(16, s) * comb(8 * s, 31), 2**98)) * c(2 * (s // 2)) ** 62
        for s in range(4, 17)
    )
    b = sum(16 * p(min(x, 1000)) for x in late[1:])
    assert 2 * 4096 * (high + low + endpoint) + 1024 * p(1300) + 176 * p(
        one
    ) + 2 * b < p(187)
    print("whole exterior grid <2^-187")


if __name__ == "__main__":
    verify()
