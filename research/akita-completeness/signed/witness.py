from fractions import Fraction
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Use assertions.")

q = 2**32 - 99
ii = pow(2, (q - 1) // 4, q)
assert (ii * ii + 1) % q == 0
C = [*range(195, 212), *range(224, 255)]
Cp = [*range(130, 176), 186]
R = list(range(60, 108))
Rp = [r for r in range(60, 109) if r not in (100, 106)]
windows = [(32, 54), (76, 88)]


def sign(i):
    assert 0 <= i < 1024
    return 1 if (i**3 + i) % 1031 < 516 else -1


def slot(r, j):
    v = 256 * r + j - 16768
    assert 0 <= v < 11 * 1024
    return divmod(v, 11)


def coefficient(r, j):
    if r < 65:
        for t in range(8):
            i, d = divmod(8 * (256 * (r - 60) + j) + t - 2, 11)
            if d == 0:
                return 2 * sign(i), t
        return 0, 0
    i, u = slot(r, j)
    return (sign(i) if u in {11 * b // 8 for b in range(8)} else 0), 0


def expand(rows, cols, z):
    a = []
    for r, shift in product(rows, range(4)):
        row = []
        for j in cols:
            v, d = coefficient(r, j)
            e, k = divmod(d + shift, 4)
            row.extend(v * pow(z, e, q) % q if t == k else 0 for t in range(4))
        a.append(row)
    return a


def determinant(a):
    n = len(a)
    assert all(len(row) == n for row in a)
    value = 1
    for j in range(n):
        p = next(i for i in range(j, n) if a[i][j])
        if p != j:
            a[p], a[j] = a[j], a[p]
            value = -value
        pivot = a[j][j]
        value = value * pivot % q
        inverse = pow(pivot, -1, q)
        for i in range(j + 1, n):
            if not a[i][j]:
                continue
            k = a[i][j] * inverse % q
            a[i][j:] = [(x - k * y) % q for x, y in zip(a[i][j:], a[j][j:])]
    return value


def layout():
    for name, rows, cols in [("C", R, C), ("Cp", Rp, Cp)]:
        for factor in [ii, q - ii]:
            det = determinant(expand(rows, cols, factor))
            assert det
            print(
                name, "factor", factor, "rank", len(rows), "expanded determinant", det
            )
    assert min(C) > 194
    for j in C:
        i, u = slot(108, j)
        k, v = slot(97, j)
        assert i == k + 256 and u == v and sign(i) == sign(k)
    for agree, differ in windows:
        for start in (agree, differ):
            section = set(range(start, start + 8))
            assert min(section) >= 32
            assert (
                sum(
                    bool(section.intersection(range(6 + 2 * r, 12 + 2 * r)))
                    for r in range(60)
                )
                <= 6
            )
            for j in section:
                i, u = slot(108, j)
                k, v = slot(97, j)
                assert u == v and (sign(i) == sign(k)) == (start == agree)
            row = 109 if start == agree else 108
            assert len({slot(row, j)[1] for j in section}) == 8
    assert {(11 * b + d) // 8 for b, d in product(range(8), range(4))} == set(range(11))
    assert 15808 + 128 * 108 + 64 == 29 * 1024
    assert 15808 + 128 * 110 == 29 * 1024 + 192
    assert {j for j in range(224) if 8 * 82 + j >= 8 * 108 + 4} == set(range(212, 224))
    for s in [0, 27, 55, 82]:
        assert s + 130 // 8 >= 16
        assert {s + j // 8 for j in range(130, 192)} == set(range(s + 16, s + 24))
    for a, reserve in enumerate(
        [
            C + [*range(76, 84), *range(88, 96)],
            C + [*range(32, 40), *range(54, 62)],
            C,
            Cp,
        ]
    ):
        target = set(range(64 * a, 64 * a + 12))
        assert not set(reserve).intersection(range(64 * a, 64 * a + 64))
        assert not (set(reserve) | target).intersection(range(212, 224))
        if a:
            assert min(set(reserve) | target) >= 32
        hits = [
            r for r in range(60) if target.intersection(range(6 + 2 * r, 10 + 2 * r))
        ]
        assert hits == [list(range(3)), list(range(28, 35)), [], []][a]
        print("row", a, "early projections", hits)


def probabilities():
    eta = max(
        Fraction(2 * 8**d * ((q + 8 ** (d + 1) - 1) // 8 ** (d + 1) + 2), q)
        for d in range(4)
    )
    assert sum(Fraction(128**i, factorial(i)) for i in range(200)) > 128 * 2**175
    assert 16**102400 * 2**65534 < q ** (62 * 256 - 1024)
    total = 0
    for a, (m, k, g) in enumerate(
        [(6, 6130, 512), (14, 4602, 0), (4, 4602, 0), (6, 4602, 0)] + [(0, 0, 0)] * 6
    ):
        first = q ** (g + 128) * 16 ** (1024 * m + k)
        second = 2 * q ** (g + 64) * 256 ** (512 * m + k)
        total += first + second
        bits = [(q**3072 // term).bit_length() - 1 for term in (first, second)]
        print("physical row", a, "both and one factor savings", *bits)
        assert bits[0] >= 18455 and bits[1] >= 2094
    assert total * 2**2093 < q**3072
    terms = [Fraction(1, 2**j) for j in (128, 175, 65534, 2093)]
    assert (2 * 8 * (43 + 42) + 8) * eta**256 < Fraction(1, 2**500)
    e = sum(terms) + Fraction(1, 2**500)
    assert Fraction(251, 250) * e < Fraction(1, 2**127)
    print("raw and selected exceptional mass < 2^-127")


if __name__ == "__main__":
    layout()
    probabilities()
