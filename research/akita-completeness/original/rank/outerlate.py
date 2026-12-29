from fractions import Fraction

assert __debug__
Z = [[16 * a + 2 * k for k in range(7)] for a in [1, 5, 15, 3]]
Y = {
    4: [255, 254, 253, 249, 247, 245, 243],
    5: [17, 19, 49, 53, 55, 57, 59],
    6: [21, 23, 25, 27, 29, 30, 31],
    7: [81, 87, 89, 91, 93, 94, 95, *range(112, 123)],
}
J = [51, 61, 62, 63, 83, 85]
L = {j for row in Z for j in row}
C = {128 * r + j // 2 for r, row in enumerate(Z) for j in row}
P = {256 * b + j for b in [4, 5, 6] for j in L | {j for row in Y.values() for j in row}}
P |= {256 * b + j + 1 for b in [4, 5, 6] for j in L}
P |= {1024 + j for j in J}
G = {512 * a + c for a in range(2, 8) for c in C}
assert all(1024 <= j < 4096 for j in P | G)
assert len(C) == len(L) == 28
assert all(j % 2 == 0 and j + 1 < 256 for j in L)
assert not C & {j + 256 * b for j in L for b in range(2)}
assert len(set(J) | {j for row in Y.values() for j in row} | L) == 73
assert all((j % 256) // 16 in (1, 3, 5, 7, 15) for j in P)
assert max(Y[7]) < 180
assert all(0 <= 512 * 7 + c - 3312 < 1024 for c in C)
assert 384 // 2**6 == 6 and 512 - 6 * 32 >= 320


def raw(values, row):
    indices = {256 * row + j - 1108 if row else 352 + j for j in values}
    assert all(0 <= i < 672 and i % 7 != 6 for i in indices)
    assert len({i // 7 for i in indices}) <= 4
    if row:
        assert all(
            i < 352 or (i - 352) // 16 in {2, 4, 6, 8, 10, 16, 18} for i in indices
        )
        assert len(values) == 7 and 384 // 2**6 == 6
    else:
        assert len(values) == 6 and 128 // 2**5 == 4


def loss(n):
    return Fraction(1, 2**n)


if __name__ == "__main__":
    for r in (4, 5, 6):
        raw(Y[r], r)
    raw(J, 0)
    assert len(Y[7]) == 18 and 384 // 2**8 == 1
    assert Fraction(5, 4) ** 128 < 2**42
    print(len(P), len(G), len(P | G))

    z = 4096 * 4 * (6 * loss(512) + loss(320))
    y = 4 * 2 ** (4 * 42) * (6 * loss(640) + loss(640 - 6 * 32))
    bits = 8 * loss(256) + loss(224)
    charge = 2 * (z + y + bits)
    print(float(charge))
    assert charge < loss(222)
