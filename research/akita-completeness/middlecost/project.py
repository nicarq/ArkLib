from fractions import Fraction as F
from itertools import product
from math import ceil

from full_control import Q, rank

PQ = F(251, 250)
S = 512 * 10**9
G = S - F(3, 5) * 509958579976
K = 5 * F(200, 199) * S / G


def roots():
    cols = [43 * r + 1 for r in range(60)]
    mon = [[32 * ((4 * r + l) % 64) + l for l in range(4)] for r in range(60)]
    assert max(x for row in mon for x in row) < 2048
    assert all([x % 32 for x in row] == list(range(4)) for row in mon)
    assert [
        (k, x) for k, row in zip(cols, mon) for x in row if k < 5 and x % 32 == 0
    ] == [(1, 0)]
    for r in (0, 32):
        assert sorted(x // 32 for row in mon[r : r + 16] for x in row) == list(
            range(64)
        )
        assert mon[r] == mon[r + 16] and r + 16 < 60
    assert (
        Q % 128 == 29
        and pow(Q, 32, 128) == 1
        and all(pow(Q, i, 128) != 1 for i in (1, 2, 4, 8, 16))
    )
    assert 2 * 2048**2 < Q
    pos = [pow(8, 2**i, Q) for i in range(8)]
    assert all((1 + v) % Q for v in pos)
    pts = [z * pow(1 + z, -1, Q) % Q for z in pos]
    eq = []
    for j in range(256):
        v = 1
        for i, x in enumerate(pts):
            v = v * (x if (j >> i) & 1 else 1 - x) % Q
        eq.append(v)
    assert all(x == eq[0] * pow(8, j, Q) % Q for j, x in enumerate(eq))
    assert pow(8, 32, Q) != 1
    print(
        "joint sparse roots, all positional odds, duplicate multiplier",
        len(cols),
        *pos,
        pow(8, 32, Q),
    )


def shift_check():
    matrix = []
    for j in list(range(16)) + list(range(64, 80)):
        for side in range(4):
            r = [0] * 128
            for offset in [0] if side == 0 else [-16 * side, 16 * side]:
                i = j + offset
                r[i % 128] += 1 if 0 <= i < 128 else -1
            matrix.append(r)
    assert rank(matrix) == 128
    print("full physical rank from 32 logical singleton directions", len(matrix))


def t0():
    signed = [1 if (r**3 + r) % 1031 < 516 else -1 for r in range(1024)]
    rows = [93, 75, 79, 72, 87, 69, 95, 88, 81, 74, 89]
    for u, x in enumerate(rows):
        assert 66 <= x <= 95
        i, v = divmod(256 * x - 16768, 11)
        assert v == u and signed[i] == -1
    for k in range(32):
        source = set()
        digits = set()
        for u, x, l, i in product(range(11), range(1), range(4), range(4)):
            j = 16 * (4 * k + i) + l
            d, v = divmod(2048 * u + j, 256)
            block, dig = divmod(d, 11)
            key = 256 * block + v
            assert (key, dig) not in digits
            source.add(key)
            digits.add((key, dig))
        assert len(source) == 128 and len(digits) == 176
        for k2 in range(32):
            if k2 == k:
                continue
            for u, l, i in product(range(11), range(4), range(4)):
                j = 16 * (4 * k2 + i) + l
                d, v = divmod(2048 * u + j, 256)
                b, e = divmod(d, 11)
                assert (256 * b + v, e) not in digits
    v = (Q - 1) // 2
    assert -3 * 8**10 + 3 * sum(8**i for i in range(10)) < -v
    assert 3 * 8**10 - 4 * sum(8**i for i in range(10)) > v
    density = F(5 * 8**10, Q) ** 128
    e = 32 * density * F(1, 5) ** 48
    assert density < 2**42 and e < F(1, 2**64)
    print("eleven common negative rows at column zero", *rows)
    print(
        "raw T0 words for one K coordinate, component digits, density ceiling",
        128,
        176,
        ceil(density),
    )
    return e


def fees():
    raw = t0() + F(3 * 32 * 12, Q) + F(218, 2**289)
    selected = PQ * raw + F(172, 10**17)
    print("selected exception, ppb at 1e-6 resolution", ceil(10**15 * selected))
    print("D fee, ppb", ceil(K * selected * 10**9))
    assert selected < F(27, 10**8)


if __name__ == "__main__":
    roots()
    shift_check()
    fees()
