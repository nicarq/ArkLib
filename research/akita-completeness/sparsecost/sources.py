from fractions import Fraction as F
from itertools import combinations, product

Q = 2**32 - 99


def check_columns():
    for j in range(2560):
        blocked = set(range(j, min(j + 27, 2560)))
        assert any(blocked.isdisjoint(range(i, i + 11)) for i in range(128, 246))
    for c in range(256):
        columns = [set() for _ in range(11)]
        for i in range(1024):
            offset = (256 * 66 + c - 16768 - 11 * i) % 256
            if offset < 11:
                columns[offset].add(i)
        for indices in columns:
            assert len(indices) == 4 and len({i % 256 for i in indices}) == 1
    for w in range(1024):
        low = [i for b in range(12) if (i := 1024 * b + w) // 16 % 3 == 0]
        assert len(low) == 4 and all(i % 48 < 16 for i in low)
    for u in range(11):
        d = min((8 * u + t) % 11 for t in range(8))
        assert d <= 7 and F(Q, 4) + 4 * 8**d < F(Q, 3)
    for c in range(256):
        for r in range(60, 65):
            residues = {(256 * r + x - 15360) % 11 for x in range(c, c + 11)}
            assert len(residues) == 11
    print("2560 supports, 256 mask columns, 1024 sides, 11 slots")


def row(b, w):
    return (1024 * b + w - 15808) // 128


def check_pivots():
    ten = six = eight = 0
    for v in range(512):
        late = [row(b, w) for b in range(24, 29) for w in (v, v + 512)]
        assert (
            min(late) >= 68 and max(late) <= 108 and len({r % 11 for r in late}) == 10
        )
        ten += 1
        for w in (v, v + 512):
            extra = row(23, w)
            rows = [row(b, w) for b in range(24, 29)]
            assert 60 <= extra <= 68
            if extra >= 65:
                assert len({r % 11 for r in (extra, *rows)}) == 6
            else:
                for residue in range(11):
                    occupied = {(256 * r + residue - 16768) % 11 for r in rows}
                    assert len(set(range(11)) - occupied) == 6
            six += 1
        u = (v - 171) % 512
        assert any(
            len({row(b, w) % 11 for b, w in product(pair, (v, v + 512, u, u + 512))})
            == 8
            for pair in combinations(range(24, 29), 2)
        )
        eight += 1
    assert 2 * 10 * (six + eight + ten) * 2**380 < 3**256
    print("lists of 10, 6 and 8 products", ten, six, eight)


def check_bounds():
    assert F(3, 5) ** (98 * 11) < F(1, 2**780)
    assert 91 * 11 > 780
    assert F(251, 250) * F(2**32, Q) ** (2048 + 6 * 128) < F(201, 200)
    assert 16**128 == 2**512 and 390 - 256 == 134
    print("exponents for rank, individual bias and integrated error", 380, 390, 134)


if __name__ == "__main__":
    check_columns()
    check_pivots()
    check_bounds()
