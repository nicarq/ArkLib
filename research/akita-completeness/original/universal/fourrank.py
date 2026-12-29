from fractions import Fraction as F

from suffix import q

assert __debug__


def windows():
    raw = {64 * b + j for b in range(4) for j in range(47, 52)}
    final = {64 * b + j for b in range(1, 4) for j in range(3, 8)}
    addresses = set()
    letters = set()
    for r in range(23, 30):
        targets = raw if r < 29 else final
        loc = range(47, 52) if r < 29 else range(3, 8)
        for j in loc:
            i = 64 * r + j - 988
            assert 65 <= i // 8 < 110 and i not in letters
            letters.add(i)
            start = 55 if i < 8 * 82 else 82
            addr = i - 8 * start
            assert addr not in targets
            addresses.add(addr)
    bits = set(range(32, 39))
    derived = set(range(47, 53))
    S = raw | final | (addresses - set(range(32))) | bits | derived
    C = set(range(32, 256)) - S
    assert len(S) == 58 and len(C) == 166
    J = S & set(range(80, 216))
    assert len(J) == 31
    assert all(65 <= 55 + j // 8 < 82 <= 82 + j // 8 < 110 for j in J)
    assert 43 * 16 + 29 * 1024 == 30384
    assert 27 * 16 + 29 * 1024 == 30128
    assert 47 * 16 + 29 * 1024 == 30448
    assert 53 * 16 + 29 * 1024 >= 30536
    assert 30128 - 29 * 1024 == 27 * 16
    assert 29888 - 29 * 1024 == 12 * 16
    assert (7 * 512 - 3312) // 8 == 34 and (11 * 512 - 3312) // 8 == 290
    return S, C


def costs():
    assert 4 * 31 * 8 - 128 >= 850
    for s in (1, 2):
        assert 7 * 8 * 64 * s - 1022 - 2048 * s >= 500
        assert 4 * (5 * 1024 * s - 1022 - 27 * 128) - 2048 * s >= 500

    def p(n):
        return F(1, 2**n)

    assert F(2**32, q) ** (45 * 2048 + 1022) < 2
    assert p(182) + p(1000) + 2**20 * p(500) < p(181)
    print("Four and intrinsic T2 image joint failure < 2^-181")


if __name__ == "__main__":
    windows()
    costs()
