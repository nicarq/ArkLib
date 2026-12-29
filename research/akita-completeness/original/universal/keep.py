from fractions import Fraction as F

from suffix import q, window

assert __debug__


def p(e):
    return F(1, 2 ** min(1000, e))


def budget(extra, weak=False):
    d = 36 * 128 + 3 * 511 + 2 * 255 + extra
    assert d == 6651 + extra
    assert 4 * 256 * 32 == 16 * 2048
    assert 128 * 32 == 2 * 2048 and 256 * 32 == 4 * 2048
    for t in range(65, 110):
        C = window(t)
        if t == 109:
            C = set(range(4, 126))
        u = 65 if t == 65 else 66 if t == 109 else 109
        assert len(C) - u >= 26
        assert 2 * ((len(C) - u) * 1024 - d) - 32768 >= 6000
    C = set(range(4, 254)) - {132, 133, 218, 219}
    if weak:
        C = set(range(4, 256)) - set(range(129, 141)) - {218, 219}
        assert len(C) == 238
        origin = 8 * (256 * 66 - 16768)
        for c in C:
            first = (origin + 8 * c) // 11 * 11
            stop = ((origin + 8 * c + 7) // 11 + 1) * 11
            assert origin <= first < stop <= origin + 8 * 258
        assert not C & {0, 1, 132, 133, 134, 135, 218, 219}
    else:
        assert len(C) == 246
    top = max(
        sum((8 * (256 * 66 - 16768 + c) + i) % 11 == 10 for c in C) for i in range(8)
    )
    print("top", top)
    anchor = F()
    vals = []
    for r in range(1, 2049):
        if r < 64:
            charge = d * r // 128
        elif r < 128:
            charge = (1533 + extra) * r // 256 + 36 * 128 + 510
        else:
            charge = d
        rank = (len(C) - 109) * r - charge
        bits = max(2 * rank, (8 * rank - 2 * r * top) // 3) - 32 * (2 * r - 1)
        vals.append((bits, r))
        anchor += 4 * p(bits)
    print(min(vals), min(vals[63:]))
    factor = F(101, 100) if weak else 4096
    goal = 146 if weak else (155 if extra else 166)
    assert 2 * factor * anchor < p(goal)
    d += 4095
    late = F()
    for r in range(1, 257):
        if r < 64:
            charge = d * r // 128
        elif r < 128:
            charge = (1533 + extra + 4095) * r // 256 + 36 * 128 + 510
        else:
            charge = d
        rank = 8 * 26 * r - charge
        bits = 4 * rank - 128 * r
        assert bits >= 350
        late += 16 * p(bits)
    assert 2 * late < p(340)
    assert F(2**32, q) ** (45 * 2048) < F(101, 100)
    total = p(182) + p(340) + p(980) + 2 * factor * anchor
    assert total < p(goal)
    print("late < 2^-340, comparison exponent", goal)


if __name__ == "__main__":
    budget(0)
    budget(511)
    budget(511, True)
