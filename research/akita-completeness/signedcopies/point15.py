from fractions import Fraction
from itertools import permutations
from math import comb
from pathlib import Path

Q = 2**32 - 99
X = Q**2048


def price(d, extra):
    return Fraction(Q**128 * 16**d + 2 * Q**64 * 256 ** ((d + extra) // 2), Q - 1)


def moving():
    for a in range(10):
        p = 64 * a
        assert len({(p + k) // 11 for k in range(28, 64)}) <= 5
        for k in [32, 36, 44, 52, 60]:
            assert len({j // 11 for j in range(p + k, p + k + 4)}) <= 2
    count = 0
    for f in range(9):
        for t in range(max(f, 1), f + 3):
            e = f + (t - f + 1) // 2
            if e == 1:
                assert t == 1 or (t == 2 and f == 0)
                d = 2048 + 2047 + 4 * 511 + 1024
                assert 10 * price(d, 64) * 2**47 < Q**1024
            else:
                d = 2048 + 2047 + 7 * 511 + 255 + 1024 * t
                assert price(d, 0) * 2 ** (8192 + 9000) < Q ** (1024 * e)
            count += 1
    print(f"moving rank cases {count}, joint upper bound <2^-47")


def masks():
    assert 2**87 <= comb(64, 31) * comb(33, 10) < 2**88
    assert (2**87 - comb(64, 31)) * 31 * 25 > 2**87 * 64 * 12
    assert 2 * 2048**2 < Q
    lower = Fraction(
        sum(comb(1024, k) * 12**k * 13 ** (1024 - k) for k in range(256)), 25**1024
    )
    atom = Fraction(comb(256, 128), 2**256)
    assert (Fraction(1, 2**128) + 64 * lower + (8 * atom) ** 64) * 2**83 < 1
    split = []
    for k in range(214):
        slots = range(6 * k, 6 * k + 6)
        if len({p // 256 for p in slots}) > 1:
            split.append(k)
            assert all(p % 256 < 4 or p % 256 >= 252 for p in slots)
    assert split == [42, 85, 170, 213]
    assert next(k for k in range(2560) if 6 * k >= 1280) == 214
    print(f"split root columns {split}, exceptional zero increase <2^-83")


def reduced():
    assert (2**32) ** 2048 < 2 * X
    price = 2 * (
        2 * Fraction(7, 8) ** (80 * 256) + 2 * Q**128 * Fraction(1, 2 ** (80 * 512))
    )
    price += 128 * sum(4 * Q**r * Fraction(1, 4 ** (80 * r - 2048)) for r in (128, 256))
    assert price * 2**3800 < 1
    for carry in (0, 1):
        ds = [d - ((carry - d + 4) % 8 - 4) for d in range(-4, 4)]
        assert max(ds.count(delta) for delta in ds) == 2
    print("two-sign reduction law <2^-3800")


def table():
    lines = Path("point15.md").read_text().splitlines()
    rows = [
        line.split("|")[1:-1]
        for line in lines
        if line.startswith("| ") and line[2].isdigit()
    ]
    assert len(rows) == 10
    for a, data in enumerate(rows):
        assert int(data[0]) == a
        i = int(data[1])
        I = set(range(i, i + 6))
        J = set(range(11)) - I
        R = [int(z) for z in data[2].split(",")]
        assert len(set(R)) == 5 and min(R) >= 98 and max(R) < 109
        powers = {int(z) for z in data[3].split(",")}
        assert len(powers) == 2 and all(p.bit_count() == 1 for p in powers)
        chosen = [int(z) for z in data[4].split(",")]
        taps = {0, *powers, sum(powers)}
        assert max(taps) < 256 and len({h % 11 for h in taps}) == 4
        support = [{(256 * r + h - 16768) % 11 for h in taps} & J for r in R]
        matches = [
            p for p in permutations(J) if all(y in x for x, y in zip(support, p))
        ]
        assert matches == [tuple(chosen)]
        target = {64 * a + 2 * (r - 96) + j for r in R for j in (0, 1)}
        assert len(target) == 10 and {k % 11 for k in target} <= I
        groups = {k // 11 for k in target}
        assert len(groups) == 2 and 3 not in groups
        assert all(64 * a + 4 <= k < 64 * a + 26 for k in target)
        assert all(28 <= 33 + k % 11 < 64 for k in target)
        tops = sum((11 * n + 10) // 8 in I for n in range(8))
        assert tops == len(J - {10}) == (4 if i == 0 else 5)
        print(f"row {a}, seed start {i}, groups {sorted(groups)}, matching {chosen}")


def grid(n, c, b):
    return comb(n + c - 2, c - 1) * b ** (n + c - 1)


def opening():
    assert 2 * 15**2 < Q
    assert abs(-(Q // 2) - 3 * (8**10 - 1) // 7) < 3 * 8**10
    assert Q // 2 + 4 * (8**10 - 1) // 7 < 3 * 8**10
    assert 8 * 256 == 2048 and 11 * 8 == 88
    d = 2048 + 2047 + 3 * 511
    assert d == 5628
    H = max(8 ** (256 * (48 - p)) * 5 ** (256 * p) * 2 ** (256 * p) for p in (4, 5))
    L = 1 + grid(d, 128, 16) + 2 * grid(d // 2, 64, 256)
    assert H * 2**28259 < X
    assert L < 2**23896
    assert H * L * 2 ** (4224 + 139) < X
    expected = Fraction(5 * 44 * 2**112, Q**4)
    mass = Fraction(1, 2**3800) + Fraction(4 * 15**16 + 10 * 40, Q**4)
    mass += 10 * (expected / (2**33 - 1) + Fraction(H * L * 2**4224, X))
    total = Fraction(251, 250) * (mass + Fraction(1, 2**47) + Fraction(1, 2**83))
    assert total * 10**12 < 4
    print("seed H <q^2048/2^28259, list L <2^23896, retained row cost <2^-139")
    print(f"selected total <{1 + int(total * 10**15)} parts per quadrillion")


if __name__ == "__main__":
    moving()
    masks()
    reduced()
    table()
    opening()
