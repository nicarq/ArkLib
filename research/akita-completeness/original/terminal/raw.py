from fractions import Fraction as F
from functools import cache
from math import comb

assert __debug__
q = 2**32 - 99
Q = q**4


@cache
def moment(pattern, k):
    if len(pattern) == 1:
        return k * pattern[0]
    left, right = pattern[: len(pattern) // 2], pattern[len(pattern) // 2 :]
    if not any(left):
        return moment(right, k)
    if not any(right):
        return moment(left, k)
    a = (moment(left, 2 * k) + moment(right, 2 * k)) // 2
    if k == 1:
        return a
    b = (
        8 * (127 - (comb(k, 2) - 1).bit_length())
        + (moment(left, k - 1) + moment(right, k - 1)) // 2
    )
    return min(a, b) - 8


def columns(j):
    return frozenset((512 * k + j) // 48 for k in range(24))


def patterns():
    result = set()
    for j in range(0, 512, 16):
        assert all(columns(j + t) == columns(j) for t in range(16))
        fixed = columns(j)
        for start in [0, 128]:
            for d in range(11):
                result.add(
                    tuple(
                        int(
                            start < c < start + 127
                            and (8 * c + d) % 11 < 8
                            and not fixed.intersection((c - 1, c, c + 1))
                        )
                        for c in range(start, start + 128)
                    )
                )
    return result


def ordinary():
    seq = patterns()
    assert len(seq) == 352
    for lost in range(-1, 8):
        cut = 6 if lost != 6 else 5
        slots = {
            tuple(
                v
                for c, v in enumerate(x)
                if c >> cut & 1 == w and (lost in (-1, 7) or c >> lost & 1 == z)
            )
            for x in seq
            for z in (0, 1)
            for w in (0, 1)
        }
        minimum = min(
            moment(tuple(22 * v for v in x for _ in range(8 if lost == 7 else 16)), 1)
            for x in slots
        )
        print("case", lost, "minimum exponent", minimum / 8, flush=True)
        assert minimum >= 8 * (330 if lost == -1 else 238)


def suffix(i, j):
    first = 128 * 2048 + 11 * 256
    second = first + 11 * 2048
    last = second + 11 * 2048
    fixed = columns(j)
    data = []
    for c in range(128, 160):
        for h in range(16):
            x = c * 2048 + 16 * i + h
            if c in fixed or (i % 16 == 15 and h == 15):
                data.append(0)
            elif first <= x < second and (x - first) // 2048 < 9:
                assert (x - first) % 2048 != 2047
                data.append(16)
            elif second <= x < last and (x - second) // 256 % 11 < 8:
                assert (x - second) % 256 != 255
                data.append(22)
            else:
                data.append(0)
    return tuple(data)


def fallback():
    seq = {suffix(i, j) for i in range(128) for j in range(0, 512, 16)}
    assert len(seq) == 334
    minimum = min(moment(x, 1) for x in seq)
    print("suffix minimum exponent", minimum / 8)
    assert minimum >= 8 * 237


def budget():
    assert F(Q, (Q - 1) ** 2) < F(1, 2**127)
    assert (F(1, 64) + F(63, 64 * 8)) ** 8 <= F(1, 2**22)
    assert F(1, 8) + F(7, 8 * 8) <= F(1, 4)
    D = (Q - 1) * F(Q - 1, Q - 2) ** 12
    normal = 2 * 45 * 128 * D * (F(1, 2**330) + F(24, Q * 2**238))
    rare = F(128, Q) * D * F(1, 2**237)
    bad = F(4 * comb(12, 2), Q**2) + 512 * normal + rare
    assert F(1024, 1023) < F(1001, 1000)
    assert F(1001, 1000) * F(201, 200) < F(101, 100)
    assert bad + F(1001, 1000) * 100 * rare < F(1, 2**178)
    assert 512 * F(1, 2**178) < F(1, 2**168)
    print("one-column additive cost <2^-178 before external comparisons")


if __name__ == "__main__":
    ordinary()
    fallback()
    budget()
