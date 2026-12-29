from fractions import Fraction
from itertools import combinations

from fullrank import where

assert __debug__
W = {k for k in range(512) if k // 16 % 2}
M = [124, 125, 126]
L = [112, 114, 116, 118]
A = {j + 128 * i for i in range(4) for j in [*range(112, 120), *M]}
markers = {41, 43, 45, 53, 49, 57}


def slot(j):
    return 32 + j // 16


def check_late():
    assert all((128 * r + j - 560) % 6 != 5 for r, j in enumerate(M, 4))
    assert all(560 <= 128 * r + j < 896 for r, j in enumerate(M, 4))
    assert set(map(slot, A)).isdisjoint(markers)
    for v in range(4):
        ell = L.copy()
        ell[2], ell[v] = ell[v], ell[2]
        c = [64 * r + j // 2 for r, j in enumerate(ell)]
        assert 184 + v == c[2]
        assert all(
            any(
                0 <= 256 * s + u - 1108 < 512 and (256 * s + u - 1108) % 7 != 6
                for s in (4, 5, 6)
            )
            for u in c
        )
        hidden = {u + 256 * i for i in range(2) for u in c}
        assert not hidden & A
        assert {j for j in hidden if slot(j) in markers} == {184 + v}
        check_early(hidden)


def check_early(hidden):
    for n in range(4):
        for banned in combinations(range(16, 32), n):
            pairs = [
                j for j in range(16, 32, 2) if j not in banned and j + 1 not in banned
            ]
            assert len(pairs) >= 4
            cells = {p for j in pairs[:4] for p in (j, j + 1)}
            assert any((512 + j) % 7 != 6 and j not in cells for j in range(16, 28))
    assert all((128 * r + j // 2) not in W for r in range(4) for j in range(16, 32, 2))
    for j in range(16, 28):
        assert 512 + j < 672 and (84 + j) not in W
    V = W - A - hidden - {j + 256 * i for i in range(2) for j in range(16, 32)}
    for i in range(12):
        planes = [[45, 57], [41, 53], [37, 43]][i % 3]
        assert all(
            (64 * i + j) % 3 == 0 and 3 <= (64 * i + j) // 3 < 252 for j in planes
        )
        m = len([j for j in V if slot(j) in planes])
        assert 2 * 7200 - (32 - m + 3 + i) * 512 >= 256
    for i in range(15, 29):
        assert sum(where(i, slot(j)) is not None for j in V) >= i + 1
    assert len([j for j in V if slot(j) in (37, 41)]) == 32
    assert (32 - 29) * 128 >= 256
    trip = []
    for i in range(6):
        triples = {
            j: (512 * i + j) // 3
            for j in V
            if (512 * i + j) % 3 == 0 and set(range(j, j + 3)) <= V
        }
        block = {c - 512 for c in triples.values()}
        clean = {j for j in triples if set(range(j, j + 3)).isdisjoint(block)}
        assert (len(clean) - 30 - i) * 512 >= 256
        trip.append(len(clean))
    assert len(V & set(range(240, 512))) >= 41
    assert len(V & set(range(80, 272))) >= 43
    print("triples", trip)
    for h in [0, 256]:
        offsets = {
            x - h for x in W - A - hidden - set(range(16, 28)) if h <= x < h + 256
        }
        for k in [4, 5, 6]:
            assert (
                sum(
                    0 <= 256 * k + j - 1108 < 672 and (256 * k + j - 1108) % 7 != 6
                    for j in offsets
                )
                > 42 + k - 4
            )
        assert (sum(j < 180 for j in offsets) - 49) * 128 >= 256


def checks():
    u = lambda n: Fraction(1, 2**n)
    assert (Fraction(5, 4) ** 128) < 2**42
    charge = (
        4
        * 2
        * (
            4 * 2**12 * (128 * u(256) + 16 * u(400 - 4 * 42) + 8 * u(320))
            + 2**10 * 2**12 * 16 * u(640 - 42)
            + 12 * u(768 - 3 * 42)
        )
    )
    assert charge < u(200)
    print(float(charge))


if __name__ == "__main__":
    check_late()
    checks()
