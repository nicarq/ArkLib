import ast
import hashlib
import sys
from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path

from classcount import singletons
from geometry import Piece, geometry
from tariffs import (
    BLOCKS,
    J2,
    Q,
    coeff,
    coeffs,
    dotpoly,
    ensemble,
    mu,
    multiply,
    one,
    polypowers,
    shapes,
    spec,
    wts,
)


def accepted():
    root = Path(__file__).resolve().parents[1] / "pool"
    rows = (root / "INDEX.tsv").read_text().splitlines()
    hashes = {line.split("\t")[1]: line.split("\t")[2] for line in rows}
    modules = [
        "CoveredTail",
        "GridExisting",
        "GridPolynomial",
        "GridSupport",
        "HingeCharge",
        "HingeOffers",
        "HingeReserve",
        "MaskClasses",
        "MaskDifference",
        "PrefixPhase",
        "ResidualCubic",
        "RowMoment",
        "ShiftedPooled",
        "ShiftedReserve",
        "TiltedResidual",
    ]
    assert len(set(modules)) == 15
    for name in modules:
        file = root / "modules" / f"{name}.lean"
        assert hashlib.sha256(file.read_bytes()).hexdigest() == hashes[f"Pool.{name}"]
    print("all 15 submitted modules match the accepted pool hashes")


def source(src):
    def loaded(path, var):
        tree = ast.parse((src / path).read_text())
        return ast.literal_eval(
            next(
                n.value
                for n in tree.body
                if isinstance(n, ast.Assign) and n.targets[0].id == var
            )
        )

    assert loaded("collective/mixture.py", "COEFFICIENTS") == coeffs
    assert list(mu) == [
        int(line.split()[-1])
        for line in (src / "collective/mixture.log").read_text().splitlines()
        if line.startswith("band")
    ]
    assert {(w, i) for w, bs in wts for i in bs} == {
        (F(x.split()[1]), int(x.split()[3]))
        for x in (src / "frequencies/prices.log").read_text().splitlines()
        if x.startswith("weight")
    }
    assert spec == tuple(
        F(int(x.split()[-1]) * 224, 400000)
        for x in (src / "frequencies/spectrum.log").read_text().splitlines()
        if " milli " in x
    )
    print("matched coefficients, means, weights and spectrum logs")


def layout():
    for b in BLOCKS:
        rows = []
        positions = {}
        for t in range(1024 * b, 1024 * (b + 1)):
            j, d = divmod(t // 16, 3)
            positions.setdefault(j, set()).add(d)
        for r in range(110):
            groups = {}
            for j, v in positions.items():
                p, _u = divmod(256 * r + j - 16768, 11)
                if 0 <= p < 1024:
                    groups.setdefault(p, []).append((j, v))
            if groups:
                rows.append(
                    tuple(
                        Piece(
                            len(arr),
                            sum(0 in v for j, v in arr),
                            tuple(j - min(positions) for j, v in arr if len(v) == 3),
                        )
                        for arr in groups.values()
                    )
                )
        assert tuple(sorted(rows)) == geometry(b)
    print("reverse layout agrees on 8192 small source polynomials")


def orbit():
    def rotate(x, n):
        return [-z for z in x[-n:]] + x[:-n] if n else x

    def proj(x, s):
        return [(x[j] + s * x[j + 64]) % Q for j in range(len(x)) if j % 128 < 64]

    def pack(x):
        g = x.copy()
        for k in range(16):
            g[k] = x[4 * k]
            g[k + 64] = x[4 * k + 64]
            for j in (1, 2, 3):
                a, b = x[4 * k + j], x[4 * k + 68 - j]
                g[k + 16 * j] = a + b
                g[k + 64 + 16 * (4 - j)] = b - a
        return g

    for s in [983270775, -983270775]:
        assert (s * s + 1) % Q == 0
        for j in range(128):
            x = [int(i == j) for i in range(128)]
            y = proj(pack(x), s)
            p = proj(x, s)
            for k in range(16):
                assert y[k] == p[4 * k]
                for u in (1, 2, 3):
                    assert (
                        y[k + 16 * u] + s * y[k + 16 * (4 - u)] - 2 * p[4 * k + u]
                    ) % Q == 0
        tube = [(n * n + 41 * n + 42) % Q for n in range(2048)]
        for z in range(16):
            assert proj(rotate(tube, 128 * z), s) == [
                v % Q for v in rotate(proj(tube, s), 64 * z)
            ]
        assert pow(s, 32, Q) == 1 and pow(-s, 32, Q) == 1
    print("128 packing basis vectors and 16 whole-chunk rotations for both signs")


def classes():
    choices = [comb(16, k) * 2**k for k in range(17)]
    bills = [
        (min(F(1), F(1, p) + F(1, q)), i + j, p * q)
        for i, p in enumerate(choices)
        for j, q in enumerate(choices)
    ]

    def mul(a, b):
        return [sum(a[j] * b[t - j] for j in range(t + 1)) for t in range(32)]

    count = [0] * 32
    total = 0
    previous = 0
    for ratio, k, n in sorted(bills, reverse=True):
        if k >= 32:
            continue
        count[k] += n
        two = mul(count, count)
        value = sum(two[i] * two[31 - i] for i in range(32))
        total += ratio * (value - previous)
        previous = value
    assert total / 2**129 == singletons()
    print("mask singleton count agrees with cumulative minimum")


def grid():
    exact, mass = ensemble(F(41, 10))
    univariate = [F(int(k == 0)) for k in range(13)]
    for j in range(128):
        w = 1 if j % 4 == 0 else 2
        univariate = [
            sum(
                comb(k, i) * univariate[k - i] * one(i) * F(w, 800) ** i
                for i in range(k + 1)
            )
            for k in range(13)
        ]
    assert all(exact[x] == prod(univariate[i] for i in x) for x in shapes)
    assert all(v >= 0 for v in mass.values())
    for i in range(4):
        a, b, k = coeff(i)
        assert -1000 < sum(t * univariate[z] for z, t in enumerate(a)) <= 0

        def raw(c, x):
            return sum(v * x**j * 400 ** (12 - j) for j, v in enumerate(c))

        for r in range(14337):
            x = r - 4816
            difference = raw(a, x) - raw(b, x)
            margin = raw(J2, x) * k.numerator - difference * k.denominator
            assert margin >= 0
            if r == 6980:
                assert not margin and difference > 0
        for series, n in ((a, 3), (b, 6)):
            cp = [1]
            moment = []
            for v in range(n + 1):
                moment.append(sum(t * univariate[j] for j, t in enumerate(cp)))
                cp = multiply(cp, series)
            for _ in range(3):
                moment = [
                    sum(comb(t, j) * moment[t - j] * moment[j] for j in range(t + 1))
                    for t in range(n + 1)
                ]
            assert all(
                z == dotpoly(exact, power)
                for z, power in zip(moment, polypowers(series, n))
            )
    print(
        "independent grid convolution agrees on",
        len(shapes),
        "partitions, 57348 correction comparisons",
    )


def small():
    assert 99 * 128 < Q
    assert sum(F(694, 1000) ** j / factorial(j) for j in range(6)) > 2
    harmonic = sum(F(1, j) for j in range(1, 17)) + 27 * F(694, 1000)
    assert 1 + 99 * harmonic < 2200
    assert F(Q + 99, Q) * one(2) < 4 * 20**2
    assert (64 * 64 * 2) < Q
    print("harmonic estimates and shortness arithmetic pass")


if __name__ == "__main__":
    accepted()
    source(Path(sys.argv[1]))
    layout()
    orbit()
    classes()
    grid()
    small()
