from fractions import Fraction as F

from outerbands import fresh, tile

assert __debug__
faces = {
    6: (36, 38, 44, 46),
    7: (32, 34, 40, 42),
    8: (48, 50, 56, 58),
    10: (20, 22, 28, 30),
}
choices = {
    2: (
        7,
        7,
        7,
        10,
        10,
        10,
        10,
        7,
        10,
        10,
        10,
        10,
        7,
        10,
        10,
        10,
        7,
        7,
        10,
        10,
        7,
        7,
        7,
        10,
        10,
        10,
        10,
        7,
        10,
        10,
        10,
        10,
    ),
    3: (
        8,
        7,
        7,
        8,
        10,
        10,
        10,
        7,
        8,
        10,
        10,
        10,
        7,
        10,
        10,
        10,
        7,
        7,
        10,
        10,
        7,
        7,
        7,
        8,
        8,
        8,
        10,
        7,
        8,
        8,
        10,
        10,
    ),
    4: (
        8,
        7,
        7,
        8,
        10,
        10,
        10,
        7,
        8,
        10,
        10,
        10,
        7,
        10,
        10,
        10,
        7,
        7,
        6,
        6,
        7,
        7,
        6,
        6,
        8,
        8,
        10,
        7,
        8,
        8,
        10,
        10,
    ),
}
low_rows = {2: set(range(23, 29)), 3: {25, 26}, 4: {25}}


def local(r, b, J):
    W = {64 * b + j for j in J}
    C = set(range(4, 254)) - {64 * a + j for a in range(4) for j in J}
    for j in J:
        i = 64 * r + j - 988
        t = i // 8
        assert 65 <= t < 110
        assert 24128 <= 1024 * r + 16 * j < 29888
        addr = i - 8 * (55 if t < 82 else 82)
        assert 0 <= addr < 224 and addr not in W
        C.discard(addr)
    assert len(W) == len(J) and min(W) >= 4 and max(W) < 256
    assert W.isdisjoint(C)
    return W, C


def directions():
    for r in range(23, 29):
        for b in (2, 3):
            J = (
                set(range(36, 64))
                if r == 23
                else {j for j in range(8, 64) if j % 8 < 4}
            )
            W, C = local(r, b, J)
            assert len(W) == 28 and len(C) >= 110
            for j in C:
                for t in range(66, 109):
                    start = 8 * (256 * t - 16768)
                    assert start <= 11 * ((start + 8 * j) // 11)
                    assert 11 * ((start + 8 * j + 7) // 11 + 1) <= start + 2048
            print("row", r, "band", b, "correction size", len(C))
    assert 108 - 65 - 42 >= 1
    assert 108 - 22 - 65 - 5 >= 1
    assert 15808 == 988 * 16
    assert 4 * 2048 == 256 * 32 and 2 * 2048 == 128 * 32
    d = 511 + 511 + 2047 + 2044 + 2 * 255 + 2 * 2048 + 119 * 128
    assert d == 24951
    for s in (1, 2):
        assert 4 * (25 * 1024 * s - d) - 32 * 64 * s >= 548
    assert F(1, 2**175) + F(1, 2**182) + F(1, 2**737) + 24 * (
        F(86, 2**4096) + F(2, 2**548)
    ) < F(1, 2**174)


def designs():
    for m, rows in choices.items():
        assert len(rows) == 32 and len(set(rows)) == m
        low = set()
        indices = set()
        for j in range(512):
            i = rows[j // 16] * 512 + j - 3312
            k = i // 8
            assert k in range(300) and i % 8 == j % 8
            r, b = divmod(k, 10)
            assert tile(r, b) == j // 8
            indices.add(k)
            if not (r in fresh and b >= 4):
                low.add((r, b))
        assert len(indices) == 64
        assert low == {(r, b) for r in low_rows[m] for b in (2, 3)}
        for u in set(rows):
            face = {j for j in range(512) if 2 * (j // 16) in faces[u]}
            assert len(face) == 64 and all(rows[j // 16] == u for j in face)
            assert all({j ^ 2**a for j in face} == face for a in (0, 1, 2, 3, 4, 6))
            assert all(len({j >> a & 1 for j in face}) == 1 for a in (5, 7, 8))
        print(
            "donor rows",
            m,
            "low pairs",
            sorted(low_rows[m]),
            "remaining",
            300 - len(indices),
        )


if __name__ == "__main__":
    directions()
    designs()
