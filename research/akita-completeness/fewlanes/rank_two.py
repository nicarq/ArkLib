from os import environ
from pathlib import Path
from sys import path

from incidence import maps, projective

ROOT = Path(environ.get("SRC", Path(__file__).resolve().parents[1])).resolve()
path.insert(0, str(ROOT / "fiveactive"))
from witnesses import Q, dimension, rank_test, reduce_lane

P = 19


def canonical(v):
    first = next(x for x in v if x % P)
    return tuple(x * pow(first, -1, P) % P for x in v)


def gram_classes():
    result = set()
    for a, b, c, d in projective(4, P):
        v = (a * a - 2 * c * c, b * b - 2 * d * d, a * b - 2 * c * d, a * d - b * c)
        x, y, z, t = v
        assert z * z - x * y == 2 * t * t
        result.add(canonical(v))
    return tuple(sorted(result))


def monomial(k):
    out = [0] * 64
    q, r = divmod(k, 64)
    out[r] = 1 if q % 2 == 0 else -1
    return tuple(out)


def add(*terms):
    return tuple(sum(a * b[j] for a, b in terms) % P for j in range(64))


def mul(x, y):
    out = [0] * 64
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    out[(i + j) % 64] += a * b * (1 if i + j < 64 else -1)
    return tuple(z % P for z in out)


def split(v):
    c = tuple(x if i % 2 == 0 else 0 for i, x in enumerate(v))
    d = tuple(v[i + 1] if i % 2 == 0 else 0 for i in range(64))
    assert add((1, c), (1, mul(monomial(1), d))) == tuple(x % P for x in v)
    return c, d


def norm_pair(x, y):
    a, b = split(x)
    c, d = split(y)
    return add((1, mul(a, c)), (-1, mul(monomial(2), mul(b, d))))


def certificate(x, y, sign):
    a, b = split(x)
    c, d = split(y)
    scale = add((1, monomial(0)), (2, monomial(2)))
    cross = add((1, mul(a, d)), (-1, mul(b, c)))
    cols = (
        norm_pair(x, x),
        norm_pair(y, y),
        add(
            (2, norm_pair(x, y)),
        ),
        mul(scale, cross),
    )
    reduced = [reduce_lane(v, sign) for v in cols]
    assert not any(any(v[1::2]) for v in reduced)
    return tuple(v[::2] for v in reduced)


def qualifies(cols, classes):
    return all(
        any(
            sum(a * b for a, b in zip(v, row, strict=True)) % P
            for row in zip(*cols, strict=True)
        )
        for v in classes
    )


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


def report():
    operator()
    classes = gram_classes()
    print("projective Gram classes", len(classes))
    for sign in (-1, 1):
        good = []
        for j in range(64):
            if qualifies(certificate(monomial(0), monomial(j), sign), classes):
                good.append(j)
        print("factor", sign, "single shifts passing", *good)
        assert 0 not in good and 1 not in good and 2 in good
        x = monomial(0)
        y = add((1, monomial(2)), (1, monomial(3)))
        cols = certificate(x, y, sign)
        assert dimension(cols) == 4 and qualifies(cols, classes)
        print("mixed-shift certificate dimension", dimension(cols))
    template = [0] * 2048
    template[0] = 7
    for i in (61, 62):
        template[1 + 32 * i] = -7
    assert rank_test([template]) == 2 and 7 * sum(128**i for i in range(5)) < Q // 2
    print("rank-two example passed", rank_test([template]))


if __name__ == "__main__":
    report()
