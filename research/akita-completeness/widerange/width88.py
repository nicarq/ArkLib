from fractions import Fraction as F

from rank import K, q


def row_sets():
    assert max((6 * (j + 88) - 1) // 256 - 6 * j // 256 + 1 for j in range(2473)) == 4
    assert max((6 * (j + 88) - 1) // 256 for j in range(256)) == 8
    assert min(K) - 88 == 65
    assert len({k for k in K if k - 88 >= 72}) == 24
    for j in range(2473):
        V = set(range(j, j + 88))
        for a in range(4):
            C = (
                set(range(32, 256))
                - set(range(216, 224))
                - set(range(64 * a, 64 * a + 53))
            )
            H = set(range(64 * a + 4, 64 * a + 12))
            D = {p + 88 if a < 2 else p - 88 for p in H}
            if a == 0 and not H & V:
                D = {p + 88 if p + 88 not in V else p + 176 for p in H}
                assert not D & V
            if a == 0 and H & V:
                assert j <= 11 and 6 * (j + 88) <= 3 * 256
                assert all(
                    x in C and x + 88 in C and x + 88 not in V for x in V if x >= 53
                )
            assert D <= C and len(D) == 8
            rows = {
                r
                for r in range(6 * j // 256, (6 * (j + 88) - 1) // 256 + 1)
                if any(6 * j <= 256 * r + x < 6 * (j + 88) for x in H | D)
            }
            assert len(rows) <= 3
    print(
        "width 88 covers all 2473 intervals, 4 strips, at most 3 early rows on paired variations"
    )


def correction():
    for a, places in [(1, range(153, 168)), (3, K)]:
        C = set(range(32, 256)) - set(range(216, 224)) - set(range(64 * a, 64 * a + 53))
        D = {k + (88 if a == 1 else -88) for k in places}
        assert set(places) | D <= C and len(places) > 6
        assert D <= set(range(32, 128)) | set(range(195, 256))
    C = set(range(32, 128)) | set(range(195, 216)) | set(range(224, 256))
    assert {j % 88 for j in C} == set(range(88))
    assert len(set(range(181, 184))) > 6 - 4
    print("all positive output corrections checked")


def fees():
    d = 24 - 6
    ell = 2047 // d
    pos = 2 * F(q**64 * 16**14330, q ** (2048 - ell))
    zero = 2 * F(q**64 * 16**13303 * 2**8192, q**2048)
    far_pos = 2 * F(q**64 * 16**12794, q**2048)
    far_zero = 2 * F(q**64 * 16**11256 * 2**16384, q**2048)
    assert max(pos, zero, far_pos, far_zero) < F(1, 2**2000)
    M = max(2 * 8**e * ((q + 8 ** (e + 1) - 1) // 8 ** (e + 1) + 2) for e in range(4))
    loss = F(251, 250) * (
        F(1, 2**20000)
        + 42 * F(2**31, q) ** 256
        + 8 * F(M, q) ** 256
        + 4 * max(pos, zero, far_pos, far_zero)
    )
    assert loss < F(1, 2**248)
    print("dimension, ell, loss", d, ell, "<2^-248")


if __name__ == "__main__":
    row_sets()
    correction()
    fees()
