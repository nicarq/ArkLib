from collections import Counter
from itertools import combinations
from os import environ
from pathlib import Path
from sys import path

HERE = Path(__file__).resolve().parent
SRC = Path(environ.get("SRC", HERE.parent)).resolve()
FEW = Path(environ.get("FEW", SRC / "fewlanes")).resolve()
path.insert(0, str(SRC / "fiveactive"))
path.insert(0, str(FEW))

from incidence import maps, projective
from witnesses import Q, dimension, rank_test, reduce_lane

if not __debug__:
    raise RuntimeError("Use assertions.")


P = 19


def monomial(k):
    power, degree = divmod(k, 64)
    return tuple((-1) ** (power % 2) if j == degree else 0 for j in range(64))


def add(*terms):
    return tuple(sum(a * row[j] for a, row in terms) % P for j in range(64))


def mul(x, y):
    values = [0] * 64
    for a, v in enumerate(x):
        if v:
            for b, w in enumerate(y):
                values[(a + b) % 64] += v * w * (1 if a + b < 64 else -1)
    return tuple(x % P for x in values)


def operator():
    for j, mat in enumerate(maps("even")):
        a, b, c, d = mat[j % 2]
        second = (
            mat[2]
            if j % 2 == 0
            else tuple(x + y for x, y in zip(mat[1], mat[3], strict=True))
        )
        assert second == (b, 2 * a, d, 2 * c)
    assert all(i * i % P != 2 for i in range(P))


def determinant_surface():
    points = Counter()
    for a, b, c, d in projective(4, P):
        delta = (a * d - b * c) % P
        if not delta:
            continue
        vals = (2 * c * c - a * a, 2 * c * d - a * b, 2 * d * d - b * b)
        x, y, z = (v * pow(delta, -1, P) % P for v in vals)
        assert (x * z - y * y + 2) % P == 0
        points[x, y, z] += 1
    assert len(points) == 342 and set(points.values()) == {20}
    directions = [(u, v, w) for u, v, w in projective(3, P) if (u * w - v * v) % P == 0]
    assert len(directions) == 20
    assert all(
        (x * w + z * u - 2 * y * v) % P for x, y, z in points for u, v, w in directions
    )
    print(
        "projective matrices, distinct normalized forms, multiplicity, rank-one directions",
        sum(points.values()),
        len(points),
        20,
        len(directions),
    )


def base():
    one = monomial(0)
    y = monomial(1)
    t = monomial(32)
    plus = add((1, one), (1, t))
    minus = add((1, one), (-1, t))
    return one, y, t, plus, minus


def axis(j):
    one, y, _t, plus, minus = base()
    if j in (0, 4):
        return one
    if j in (2, 6):
        return mul(y, plus)
    ratio = plus if j in (1, 5) else minus
    return add((1, one), (1, mul(y, ratio)))


def packed(a, j):
    vec = maps("even")[j][j % 2]
    return add(
        *((v, monomial(2 * a + i)) for v, i in zip(vec, (0, 1, 32, 33), strict=True))
    )


def other(v):
    return tuple((v[i + 1] if i % 2 == 0 else 2 * v[i - 1]) % P for i in range(64))


def physical():
    operator()
    one, _y, t, plus, minus = base()
    assert add((1, mul(t, t)), (1, one)) == (0,) * 64
    assert mul(plus, minus) == add((2, one))
    for sign in (-1, 1):
        columns = [reduce_lane(monomial(2 * i), sign) for i in range(32)]
        assert all(dimension(pair) == 2 for pair in combinations(columns, 2))
        assert dimension(columns) == 16
    for j in range(8):
        shift = 32 if j in (3, 4, 5, 6) else 0
        scale = -1 if j == 7 else 1
        for a in range(16):
            expected = add((scale, mul(monomial(2 * a + shift), axis(j))))
            assert packed(a, j) == expected
            assert other(other(expected)) == add((2, expected))
    for parity in (0, 1):
        labels = [packed(a, j) for a in range(16) for j in range(parity, 8, 2)]
        assert dimension(labels) == 64
    print("verified 128 physical directions, two full bases and 992 projected pairs")


def rank_of_test(w, lanes, sign=0):
    rows = [mul(v, x) for v in (w, other(w)) for x in lanes]
    return dimension([reduce_lane(v, sign) for v in rows] if sign else rows)


def examples():
    one, y, _t, _plus, _minus = base()
    odd = (axis(1), other(axis(1)))
    even = (one, y)
    omega = add((1, monomial(16)), (1, monomial(-16)))
    quad = (one, omega)
    assert mul(omega, omega) == add((2, one))
    eigen = add((1, packed(0, 0)), (-1, packed(8, 6)))
    assert eigen == add((1, one), (1, mul(y, omega)))
    assert other(eigen) == mul(omega, eigen)
    for sign in (-1, 0, 1):
        for j in range(8):
            assert rank_of_test(axis(j), even, sign) == 3 + j % 2
            assert rank_of_test(axis(j), odd, sign) == 4 - j % 2
            assert rank_of_test(axis(j), quad, sign) == 4
        assert rank_of_test(eigen, quad, sign) == 2
        for lanes in (odd, even, quad):
            assert rank_of_test(add((1, one), (1, y)), lanes, sign) >= 2
    for name, lanes in (("even", even), ("odd", odd), ("quadratic", quad)):
        template = [0] * 2048
        for h, lane in enumerate(lanes):
            for j, x in enumerate(lane):
                y0 = (x + 9) % P - 9
                template[h + 32 * ((64 - j) % 64)] = (1 if j == 0 else -1) * 3 * y0
        assert rank_test([template]) == 2
        assert max(map(abs, template)) * sum(128**i for i in range(5)) < Q // 2
        print(
            "old lane rank",
            2,
            "example",
            name,
            "pure ranks",
            rank_of_test(axis(0), lanes),
            rank_of_test(axis(1), lanes),
            "two-coordinate eigenvector rank",
            rank_of_test(eigen, lanes),
        )
    assert 0 < (16**8 - 1) // 15 < Q and 16 < Q


if __name__ == "__main__":
    determinant_surface()
    physical()
    examples()
