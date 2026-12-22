from fractions import Fraction as F
from math import comb

Q = 2**32 - 99
FIELD = Q**4
COMMON = F(1, 2**55)
FIXED = F(1, 2**105)
GOOD = F(3, Q**6)


def removed(r, v):
    return F(2**32, Q) ** 2048 * F(5, 32) ** r * 2**v


def labels():
    for b, i in ((14, 0), (15, 768)):
        r, first = divmod(16768 + 11 * i, 256)
        assert 32 * (b - 12) <= r < min(109, 32 * (b - 11))
        assert first % 8 == 0 and first + 8 <= 256
        print("block, active label, row, first slot", b, i, r, first)
    for start in range(4):
        cells = set()
        for j in range(128):
            top = 0
            for h in range(8):
                layer = 8 * (start + h) + j // 16
                top += layer % 11 == 10
                for i in range(16):
                    entry = (layer // 11, layer % 11, 16 * (j % 16) + i)
                    assert entry not in cells
                    cells.add(entry)
            assert top <= 1
        assert len(cells) == 128**2
    assert (2**31 + 4 * sum(8**i for i in range(10))) // 8**10 == 2


def cost():
    common = comb(128, 16) * (16 * 8**16 * removed(128, 16) + F(80, FIELD))
    assert common < COMMON
    bad = 0
    count = 0
    for length in (2, 3):
        n = 2**length - 1
        choices = comb(3, length)
        v = 16 - 2 ** (4 - length)
        for s in range(length - 2, 5):
            a = 2 ** (s + 3 - length)
            b = n * 2 ** (4 - s)
            r = (a - 1) * (b - 1)
            m = choices * comb(4, s)
            bad += m * a * b * removed(r, v)
            count += m
            print(
                "variables, rows, columns, forced digits, top cap, occurrences",
                length,
                a,
                b,
                r,
                v,
                m,
            )
    assert count == 63 and bad < FIXED
    common_roots = 4 * 8 * 4
    bad_minor = 3 * 8 * 2
    outer = 10 * count * 6
    assert F(2, Q**6) + F(common_roots + bad_minor + outer, FIELD**2) < GOOD
    print("common and per-frequency Boolean bound exponents", 55, 105)
    print(
        "three-variable corrections in units of inverse squared field size",
        common_roots,
        bad_minor,
        outer,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    labels()
    cost()
