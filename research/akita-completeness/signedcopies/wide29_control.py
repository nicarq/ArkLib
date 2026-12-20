from fractions import Fraction
from itertools import product
from math import prod


def assembly():
    radix8_before = (256 + 2048 + 9 * 256) * 11
    b_start = 128 * 2048 + radix8_before
    assert divmod(b_start, 2048) == (152, 1536)
    on_k = [0] * 27
    for plane, band, word in product(range(32), range(8), range(256)):
        i = b_start + plane * 2048 + band * 256 + word
        j, within = divmod(i, 2048)
        if 153 <= j < 180:
            on_k[j - 153] += 1
            assert within // 256 == (band - 2) % 8
            assert plane == j - 153 + int(band < 2)
    assert set(on_k) == {2048}
    after = b_start + 32 * 9 * 256
    for width in (128, 64):
        after += width * 11 * 2
        if width == 128:
            after += width * 32 * 2
    assert 194 < after / 2048 <= 195
    pos = (3 * 256 * 2048) + (110 * 8 * 512) - (29 * 64 * 2048)
    near = []
    for r, group in product(range(110), range(8)):
        if pos >= 0:
            near.append((r, group, pos // 2048))
        pos += 256 * 8
    assert near == [(108, j, j - 4) for j in range(4, 8)] + [
        (109, j, j + 4) for j in range(8)
    ]
    pos += 8 * (512 + 2048 + 5 * 256)
    for width in (128, 64):
        pos += 32 * (5 * 256 if width == 128 else 2 * 128) + 2 * width * 8
    assert 52 < pos / 2048 <= 53
    print("ordinary, binary and final slot positions rebuilt")


def check_orbits():
    modulus = 47
    total = 0
    for bit in range(1, 5):
        step = 1 << bit
        for sign, offset in product((-1, 1), range(modulus)):
            words = [(j, (sign * j + offset) % modulus) for j in range(modulus)]
            partners = {}
            for j, z in words:
                delta = step if j & step == 0 else -step
                if 0 <= j + delta < modulus and 0 <= z + sign * delta < modulus:
                    partners[j] = j + delta
                    assert words[j + delta][1] == z + sign * delta
                    for a, b in zip(words[j], words[j + delta]):
                        assert a % step == b % step and (a ^ b) & step
            assert modulus - len(partners) <= 4 * step
            assert all(partners[v] == k for k, v in partners.items())
            total += 1
    print(total, "signed two-band orbit partitions")


def subspaces(n):
    level = {frozenset([0])}
    while level:
        yield from level
        level = {
            s | {v ^ x for x in s}
            for s in level
            for v in range(1, 1 << n)
            if v not in s
        }


def check_scalar():
    mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    tested = 0
    for w in subspaces(6):
        restrictions = [{v % (1 << (2 * i)) for v in w} for i in range(4)]
        states = [{j: 0 for j in range(4)}]
        for i in range(1, 4):
            prev, now = restrictions[i - 1 : i + 1]
            extensions = []
            for lambdas in states:
                bad = []
                for h in range(4):
                    lift = {
                        j: z + (mul[h][j] << (2 * (i - 1))) for j, z in lambdas.items()
                    }
                    keep = {j: z for j, z in lift.items() if z in now}
                    if (
                        i == 1
                        and h == 0
                        or len(keep) ** 2 * len(prev) > len(lambdas) * len(now)
                    ):
                        bad.append(h)
                    else:
                        assert len(keep) ** i <= len(now)
                        extensions.append(keep)
                assert len(bad) <= 1
            states = extensions
        tested += 1
    assert tested == 2825
    print(tested, "subspaces on three lines over the four-element field")


def prices():
    modulus = 4294967197
    data = [
        (3, (9, 3), (12, 4), (22, 5)),
        (3, (9, 2), (11, 3), (18, 4)),
        (2, (9, 1), (11, 2), (16, 3)),
        (2, (9, 0), (10, 1), (14, 2), (23, 3)),
        (1, (10, 0), (13, 1), (19, 2)),
        (1, (13, 0), (17, 1)),
        (0, (16, 0), (23, 1)),
        (0, (20, 0)),
    ]
    for u, (a0, *rows) in enumerate(data, start=1):
        c = 2047 + 511 * (1 + u)
        configurations = [(a0 * 1024 + c + 5112, 2048, 16384)]
        configurations += [(g * 1024 + c + 6650, 2048 - c // d, 0) for d, g in rows]
        for width, words, unknown in configurations:
            degree = prod(Fraction(width + j, 1 + j) for j in range(127))
            bound = 2 * degree * 2 ** (4 * (width + 127) + unknown)
            assert bound * 2**96 < modulus**words
    p = (Fraction(1, 2) + Fraction(2**30, modulus)) ** 256
    assert 251 * (
        54 * p + 4 * Fraction(1, 2**96) + Fraction(3, 2**502)
    ) < 250 * Fraction(1, 2**90)
    print("exact bilinear list and selected bound pass")


if __name__ == "__main__":
    assembly()
    check_orbits()
    check_scalar()
    prices()
