from fractions import Fraction as Q
from itertools import product

from sixcolumns import price

assert __debug__

C = 256
D = 8 * C
P = 2**32 - 99
RULES = {
    "a": (2, 5, 2, 4, 7),
    "b": (0, 3, 1, 6, 4),
    "c": (3, 6, 0, 4, 5),
    "d": (3, 6, 1, 4, 6),
    "e": (1, 4, 2, 5, 6),
    "f": (0, 0, 2, 5, 2),
    "g": (1, 1, 0, 4, 0),
    "h": (3, 3, 1, 2, 3),
    "i": (2, 5, 0, 5, 4),
    "j": (2, 4, 2, 4, 6),
    "k": (1, 3, 1, 5, 4),
    "l": (4, 6, 0, 3, 5),
}
CHAINS = ("abc", "adc", "ebc", "fgh", "abi")


def window(key):
    start, t, _, _, _ = RULES[key]
    cols = range(start, start + (4 if key < "j" else 3))
    assert t in cols and cols.stop <= 7
    return cols


def shift(groups, n):
    return {(r, (i + n) % 8) for r, i in groups}


def possible(key, support):
    cols = set(window(key))
    t = RULES[key][1]
    return cols & support != {t}


def grid(strings):
    return {(r, int(i)) for r, indices in enumerate(strings) for i in indices}


def verify(chain):
    seed = grid(("567", "07", "01") if chain == "jkl" else ("0567", "0167", "012"))
    full = 8 if chain == "jkl" else 12
    assert len(seed) == full - 1
    current = seed
    total = Q()
    for key in chain:
        _, t, i, d, y = RULES[key]
        target = (i, (y + d) % 8)
        assert target not in current
        p = 0
        g = 0
        for r, j in product(range(3), window(key)):
            start = 8 * (2 * r + j)
            for x in range(start, start + 8):
                if (r, j) == (i, t):
                    if x // 11 == y:
                        p += 3 - (x % 11 == 10)
                elif (r, (x // 11 + d) % 8) not in current:
                    g += 3
        assert p > 0
        total += Q(C * g + 200, p)
        current = current | {target}
    assert shift(seed, 1) <= current or shift(seed, -1) <= current
    assert total < C
    print(chain, "sum of upper ranks under a 200-bit gain", total)


def check_paths():
    for a in range(128):
        support = {i for i in range(7) if (a >> i) & 1}
        assert any(all(possible(k, support) for k in s) for s in CHAINS)
    for chain in (*CHAINS, "jkl"):
        verify(chain)
    for key in "jkl":
        _, t, i, *_ = RULES[key]
        r, s = (k for k in range(3) if k != i)
        cols = tuple(j + 2 * r for j in window(key) if j != t)
        assert price(2 * (s - r), cols, cols) >= 1


def check_positions():
    n = 0
    for t in range(65, 93):
        assert (256 * 8) % 11 == 2
        start = t * 256 - 16768
        for j in range(246):
            if start + j < 0 or (start + j) % 11:
                continue
            for r, d in enumerate([0, 2, 4]):
                f = start + j + 8 * r * 256
                assert f % 11 == d and f // 11 < 1024
                assert (f + 6) // 11 == f // 11
        places = [(28 + 8 * (t % 8) + i) % 64 for i in range(8)]
        zones = [range(8)] if t % 8 != 4 else [range(4), range(4, 8)]
        for zone, r in product(zones, range(3)):
            active = [i for i in zone if places[i] % 3 == r]
            assert 1 <= len(active) <= 3
            assert len({i % 4 for i in active}) == len(active)
            for i in active:
                for row in (t, t + 8, t + 16):
                    assert (15808 + 128 * row + 16 * i) % 1024 == 16 * places[i]
                assert {u // 8 for u in range(16 * i, 16 * (i + 1))} == {
                    2 * i,
                    2 * i + 1,
                }
            n += 1
    assert n <= 168
    return n


def check_mass():
    n = check_positions()
    assert Q(2**32, P) ** D < 2
    assert 7 * 3 * C > 5300
    assert Q(5 * 2**32, 4 * P) ** D * Q(1, 8 ** (7 * C)) < Q(1, 2**4700)
    assert Q(2**32, P) ** (3 * 3 * C) < Q(1001, 1000)
    scan = 260 * Q(1, 2**187)
    pairs = 642 * Q(1, 2**255) + 6 * Q(1, 2**5300)
    local = scan + 3 * pairs + 4 * Q(1, 2**4700) + Q(1, 2**199)
    assert local < Q(1, 2**178)
    total = n * (4 * local + 6 * Q(1, 2**168))
    assert total < Q(1, 2**157)
    print(n, "tests with total deletion < 2^-157")


if __name__ == "__main__":
    check_paths()
    check_mass()
