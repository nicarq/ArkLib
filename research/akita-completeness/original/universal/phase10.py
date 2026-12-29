from fractions import Fraction as F
from math import gcd

assert __debug__

q = 2**32 - 99
start = 16768


def top(x):
    for _ in range(10):
        x = (x + 4) // 8
    return x


def verify():
    h = q // 2
    assert 3 * sum(8**j for j in range(11)) >= h
    assert (top(-h), top(h)) == (-2, 2)
    price = 2 * 11 * 10 * F(5 * 8**9, q) ** 256
    assert price < F(1, 2**677)
    assert F(2**32, q) ** (9 * 2048) < F("1.01")
    for size in (1, 2, 4, 8, 16):
        L = 11 * size
        assert L <= 256 and gcd(L, 256) == size and start % size == 0
        phases = [(256 * b - start) % L for b in range(66, 109)]
        assert set(phases) == set(range(0, L, size))
        for b in range(24, 29):
            indices = {(1024 * b + k - 15808) // 128 for k in range(1024)}
            assert len(indices) == 9 and min(indices) >= 66 and max(indices) <= 108
            assert len({(256 * t - start) % L for t in indices}) == 9
        for d in range(L):
            chunk = next(j for j in range(4) if (8 * d + j) % 11 < 10)
            a, rem = divmod(8 * d + chunk, 11)
            assert 0 <= a < 8 * size and rem < 10
            assert 256 * chunk + 255 < 1024
        for r in range(size):
            sites = set(range(r, L, size))
            for omitted in set(phases):
                for pivot in sites:
                    letter = (pivot + omitted) % L
                    assert {
                        (letter - b) % L for b in phases if b != omitted
                    } == sites - {pivot}
    print("all ten-phase projections: five periods, all omissions, loss below 2^-677")


if __name__ == "__main__":
    verify()
