from fractions import Fraction as F
from math import comb

Q = 2**32 - 99
N = 2048
WIDTH = 128


def address_set(row):
    return [
        c for c in range(153, 184) if {(6 * c + j) // 256 for j in range(6)} == {row}
    ]


def placement(group):
    bits = set()
    starts = []
    for b in range(8):
        rows = {(16768 + 11 * (128 * b + c // 11)) // 256 for c in group}
        assert max(rows) < 109
        residues = {r % 8 for r in rows}
        assert len(residues) == 1
        starts.extend(residues)
        for c in group:
            d = c - 152 - (6 + b) // 8
            assert 0 <= d < 32
            for i in range(256):
                pos = 128 * N + 50688 + 2048 * d + 256 * b + i
                assert divmod(pos, N) == (c, 256 * ((6 + b) % 8) + i)
                bits.add((b, d, i))
    assert len(bits) == len(group) * N
    assert starts == [2, 7, 5, 2, 0, 5, 3, 0]
    for mask in range(256):
        a = {r for r in range(8) if mask >> r & 1}
        assert sum(r in a for r in starts) <= 2 * len({r % 4 for r in a})
    print("slots, leading live row residues", (min(group), max(group)), starts)


def cells():
    pre = 15808 + 109 * 128
    by_cell = [[] for _ in range(128)]
    for i in range(N):
        for d in range(8):
            z, u = divmod((i // 256 * 8 + d) * 256 + i % 256, WIDTH)
            assert u == i % 128
            by_cell[z].append((i, d))
    assert pre == 29760
    windows = set()
    for z, words in enumerate(by_cell):
        q = words[0][0]
        assert words == [(q + i, words[0][1]) for i in range(128)]
        assert (pre + z) // 1024 == 29 and (pre + z) % 1024 == 64 + z
        windows.add(q)
    assert windows == set(range(0, N, 128))
    print("T1 cells, word windows", len(by_cell), len(windows))


def margin(bound):
    b = bound.denominator.bit_length() - bound.numerator.bit_length()
    while bound * 2**b >= 1:
        b -= 1
    while bound * 2 ** (b + 1) < 1:
        b += 1
    return b


def obstruction(j, k, w=WIDTH):
    degree = comb(j * N + w - 1, w - 1)

    def price(l):
        m = 128 * (l + 1) if l else 256
        dim = 511 + 256 * l + (255 * k if l else 0)
        return F(2**32, Q) ** m * F(w * degree * 2 ** (dim + w - 1), 2 ** (m * j))

    fixed = price(0) + F(1, 2**44000)
    varying = [price(l) for l in range(1, k + 1)]
    assert max(varying) == varying[0]
    loss = fixed + max(varying)
    print(
        "size, slice cap, degree bits, strict margins at rank 0, rank >=1, union of 16",
        j,
        k,
        degree.bit_length(),
        margin(fixed),
        margin(max(varying)),
        margin(16 * loss),
    )
    return loss


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for r in [3, 4]:
        group = address_set(r)
        assert len(group) == 17 if r == 3 else len(group) == 13
        placement(group)
    cells()
    assert 16 * obstruction(17, 8) < F(1, 2**199)
    assert 16 * max(obstruction(13, 4), obstruction(17, 4)) < F(1, 2**244)
