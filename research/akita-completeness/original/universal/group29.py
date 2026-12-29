from fractions import Fraction as F

from suffix import checkwindows
from together import bands, columns, lows, q, union, ysets

assert __debug__


def geometry(k, ts):
    B = (2 * k, 2 * k + 1)
    C = (
        set(range(2, 254))
        - set(range(129, 141))
        - {218, 219}
        - {2 * t + j for t in ts for j in (0, 1)}
    )
    C -= {64 * b + j for b in B for j in [10, 11, 12, 13]}
    ob = union(columns(r) for r in lows(k) if r < 12)
    for t in ts:
        s = (256 * t - 16768) * 8

        def gr(c, s=s):
            return set(range((s + 8 * c) // 11, (s + 8 * c + 7) // 11 + 1))

        E = union(gr(c) for c in ob)
        C = {c for c in C if gr(c).isdisjoint(E)}
    return C


def count(k):
    return sum(len(bands(k, b)) for b in range(4))


def d(k):
    return 2044 + 4 * 255 + 128 * (count(k) + 2)


def verify():
    checkwindows()

    def p(n):
        return F(1, 2**n)

    assert q**256 > 2**8000
    assert 2 * 1024 * 2048 * 99 < 2**32
    a = [1]
    for _ in range(6):
        a = [sum(a[max(0, i - 3) : i + 1]) for i in range(len(a) + 3)]
    c = F(a[9], 4**6)
    assert c == F(max(a), 4**6)
    print("sixfold atom", c)
    for k, ts in [(0, [66, 67, 68, 69, 96, 97]), (1, [66, 67, 68, 69, 70, 77])]:
        B = (2 * k, 2 * k + 1)
        from together import colors, tile

        assert {b for b in range(4) if colors[tile(29, b)] == k} == set(B)
        assert count(k) == 10 + 2 * k
        assert ysets(k)[1] == set(range(100, 109))
        assert lows(k) == ({3, 9, 16, 28} if not k else {4, 10, 15, 17, 28})
        ob = union(columns(r) for r in lows(k) if r < 12)
        assert not ob & set(range(129, 141))

        def fresh(t, C):
            start = 8 * (256 * t - 16768)
            for j in C:
                assert start <= ((start + 8 * j) // 11) * 11
                assert ((start + 8 * j + 7) // 11 + 1) * 11 <= min(
                    start + 2048, 8 * 11264
                )

        C = set(range(2, 126)) - {64 * b + j for b in B for j in range(10, 14)}
        fresh(109, C)
        assert len(C) >= 116
        for b in range(2):
            for r in bands(k, b):
                if r < 12:
                    assert min(columns(r)) >= 128
                assert r != 15
        for signs in [1, 2]:
            assert 2 * ((len(C) - 74) * 1024 * signs - d(k)) - 32768 * signs > 30000
        C = geometry(k, ts)
        assert not k or not C & {154, 155, 218, 219}
        assert len(C) == 182
        for t in ts:
            fresh(t, C)
        assert all(t < 100 for t in ts) and (not k or all(t < 96 for t in ts))
        top = max(
            sum((8 * (256 * t - 16768 + c) + j) % 11 == 10 for c in C)
            for t in ts
            for j in range(8)
        )
        ranks = [
            (len(C) - 75) * r - (d(k) * r // 128 if r < 64 else d(k))
            for r in range(2049)
        ]
        assert ranks[1] >= 70
        cost = F()
        for r in range(2, 2049):
            bits = max(2 * ranks[r], (8 * ranks[r] - 2 * top * r) // 3) - 32 * (
                2 * r - 1
            )
            assert bits >= 245
            cost += 4 * p(min(bits, 1000))
        assert 2 * 6 * cost < p(235)
        assert 2 * 2047 * c ** ranks[1] < p(185)
        print(k, "scalar", d(k), "anchor top, rank", top, ranks[1])
        for lo, h, base in [(80, 216, 55), (2, 144, 82)]:
            C = set(range(lo, h)) - {64 * b + j for b in B for j in [10, 11]}
            assert all(65 <= base + j // 8 < 100 for j in C)
            n = len(C)
            scalar = d(k) + 4095
            print("late", base, n, scalar)
            cost = F()
            for r in range(1, 257):
                rank = 8 * (n - 110) * r - (scalar * r // 128 if r < 64 else scalar)
                bits = 4 * rank - 32 * (4 * r)
                assert bits > 240
                cost += 16 * p(min(bits, 1000))
            assert 2 * cost < p(228)
    assert 2 * (
        p(182)
        + 2 * p(178)
        + 2 * p(578)
        + p(235)
        + p(185)
        + 2 * p(228)
        + p(29995)
        + p(4000)
    ) < p(175)
    print("two low 29 releases <2^-175")


if __name__ == "__main__":
    verify()
