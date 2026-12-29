from math import comb

from rich import energy

from middle import geometry

assert __debug__


def detector():
    energy()
    assert comb(128, 31) >= 2**98
    assert 4 * 4**2 < 2**32 - 99
    assert 256 * (7 * 3 + 2) - 1024 * 3 - 1 - 4 * 129 >= 2200
    assert 8 * 2 * (44 + 1) * 1000000002 < 2**10 * 1000000000


def narrow():
    for r in (0, 1, 2, 3, 4, 5, 10, 11):
        zero = [
            t
            for row, n in geometry(r).items()
            for _ in range(n)
            for l, t in row
            if l == 0
        ]
        assert len(zero) <= 8 and all(t == 1 for t in zero)
    assert 8 * 255 < 2 * 1024


if __name__ == "__main__":
    detector()
    narrow()
    print("both big signs for every dual and narrow support check")
