from fractions import Fraction as F
from math import comb

assert __debug__


def atoms(b):
    u = 64 - b
    return min(
        2**128,
        sum(
            comb(u, i) * comb(u - i, j) * 2 ** (i + j)
            for i in range(32)
            for j in range(11)
            if 41 - b <= i + j <= u
        ),
    )


def check():
    assert comb(64, 31) * comb(33, 10) >= 2**87
    for b in range(65):
        assert atoms(b) ** 20 <= 2 ** (2560 - 9 * b)
        assert atoms(b) ** 5 <= 2 ** (640 - 9 * b + 22)

    touching = [set() for _ in range(60)]
    inside = [set() for _ in range(60)]
    for k in range(640, 2560):
        rows = {(6 * k + j) // 256 for j in range(6)}
        for r in rows:
            touching[r].add(k)
        if len(rows) == 1:
            inside[next(iter(rows))].add(k)
    assert not any(touching[:15])
    assert max(map(len, touching)) <= 44
    first = 2 * 32 * (1024 - 23 * 44)
    assert 9 * first >= 20 * (12 + 45 + 250)
    layouts = set()
    for r in range(15, 60):
        assert len(inside[r]) == 42
        layouts.add(tuple(sorted(6 * k % 256 for k in inside[r])))
    assert len(layouts) == 3
    missing = 984
    pivots = 2 * (1024 - (1920 - 45 * 42))
    lower = 32 * pivots - 42 * missing
    rank = lower - 3 * 42 * 16 - (45 * 128 - missing)
    assert 9 * rank - 22 * 1024 >= 5 * (12 + 24 + 4 * 45 * 128 + 250)
    assert F(".068") * 71 * F(".29376") < missing * F(".001448")
    print(first, lower, rank)


if __name__ == "__main__":
    check()
