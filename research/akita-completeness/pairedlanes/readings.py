from fractions import Fraction
from os import environ
from pathlib import Path
from sys import path

SRC = Path(environ.get("SRC", Path(__file__).resolve().parent.parent))
path.insert(0, str(SRC / "fewlanes"))

from incidence import maps, rank
from mask_law import Q


def packing(v):
    result = [None] * 128
    for a in range(16):
        for k in (0, 64):
            result[a + k] = v[4 * a + k]
        for j in range(1, 4):
            x, y = v[4 * a + j], v[4 * a + 68 - j]
            result[a + 16 * j] = x + y
            result[a + 128 - 16 * j] = y - x
    assert None not in result
    return result


def shifts(v, i):
    return v[i % 128] * (-1 if (i // 128) % 2 else 1)


def columns(j):
    v = packing([int(b == j) for b in range(128)])
    return [v] + [
        [shifts(v, k - b) + shifts(v, k + b) for k in range(128)] for b in (16, 32, 48)
    ]


def turn(x):
    return x[1], 2 * x[0]


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def shear(x):
    return x[0], x[1] - x[0]


def local(row, side, i):
    return row[side] + i * row[side + 4], row[side + 2] + i * row[side + 6]


def factors():
    assert Q == 2**32 - 99 and Q % 8 == 5
    assert pow(2, (Q - 1) // 2, Q) == Q - 1
    i = pow(2, (Q - 1) // 4, Q)
    assert (i * i + 1) % Q == 0
    for order, degree in ((64, 16), (128, 32)):
        assert all(pow(Q, d, order) != 1 for d in range(1, degree))
        assert pow(Q, degree, order) == 1
    assert 2 * 64**2 < Q
    for root in (i, -i):
        assert (root * (1 - root) ** 2 - 2) % Q == 0
    print("factor degrees 16 and 32, two square-root signs", i, Q - i)
    return i


def four_rows():
    i = factors()
    table = maps("both")
    transposed = [columns(j) for j in range(128)]
    for a in range(16):
        indices = [4 * a + k + offset for offset in (0, 64) for k in range(4)]
        for b in range(8):
            for t in range(4):
                row = [data[t][a + 16 * b] for data in transposed]
                assert all(not x or j in indices for j, x in enumerate(row))
                assert tuple(row[j] for j in indices) == table[b][t]
    for b, (e0, e1, e2, e3) in enumerate(table):
        for root in (i, -i):
            x, y = local(e0, 0, root), local(e1, 0, root)
            assert (x == (0, 0)) == (b % 2 == 1)
            assert (y == (0, 0)) == (b % 2 == 0)
            z = add(add(x, x), turn(x))
            joint = [u + v for u, v in zip(e1, e3, strict=True)]
            for row, r, s in (
                (e0, x, y),
                (e2, turn(x), turn(y)),
                (e1, y, z),
                (joint, turn(y), turn(z)),
            ):
                for side, target in enumerate((r, shear(s))):
                    actual = local(row, side, root)
                    assert all(
                        (a - b) % Q == 0 for a, b in zip(actual, target, strict=True)
                    )
    for parity in range(2):
        first = [table[j][parity][::2] for j in range(parity, 8, 2)]
        assert rank(first, Q) == 4
    print("four maps on 128 packed coordinates, both components and both parity bases")


def transpose():
    for j in range(64):
        for k in range(64):
            s = -1 if j + k >= 64 else 1
            a = (j + k) % 64
            assert (a - j) % 64 == k and (-1 if a < j else 1) == s
    for end in (8192, 15360):
        start = 0 if end == 8192 else 8192
        complete = [j for j in range(2560) if start <= 6 * j and 6 * j + 5 < end]
        expected = range(1365) if start == 0 else range(1366, 2560)
        assert complete == list(expected)
        crossing = sum(6 * j // 256 != (6 * j + 5) // 256 for j in complete)
        print(
            "complete columns, including crossings", complete[0], complete[-1], crossing
        )
    print("transpose identities", 64**2)


def exceptional():
    weights = [1 if j % 4 == 0 else 2 for j in range(128)]
    numerators = []
    for side in range(2):
        chosen = [j for j in range(128) if (j // 16) % 2 == side]
        numerators.append(
            sum(
                weights[x] * weights[y]
                for x in chosen
                for y in chosen
                if (x - y) % 16 == 8
            )
        )
    value = Fraction(6 * numerators[0] * numerators[1], sum(weights) ** 4)
    assert value == Fraction(507, 307328) < Fraction(2, 1000)
    print("opposite groups, parity numerators, quartic share", *numerators, value)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    four_rows()
    transpose()
    exceptional()
