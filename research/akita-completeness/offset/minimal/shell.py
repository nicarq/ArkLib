"""Certify the inner mask count for the 128-coordinate, weight-31 challenge."""

import sys
from fractions import Fraction
from math import comb, factorial, lcm
from pathlib import Path

ARCHIVE = Path(__file__).resolve().parents[2]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ARCHIVE))
from moments import unnormalized
from verify_moments import shifted

DEGREE = 60
SCALE = 10_000
CUT = Fraction(1_689_999, SCALE)
NODES = (1, 4, 9, 18, 28, 41, 57, 75, 95, 117, 142, CUT, 198, 229, 261, 295, 330,
         367, 405, 443, 482, 522, 561, 601, 640, 678, 715, 752, 786, 820, 853)
DIM, WEIGHT = 128, 31


def multiply_linear(poly, a, b):
    return [a * x + b * y for x, y in zip(poly + [0], [0] + poly)]


def majorant():
    """Hermite interpolant to the unit step, with zero derivative away from CUT."""
    result = [0] * (DEGREE + 1)
    for x in NODES:
        if x < CUT:
            continue
        basis = [1]
        slope = 0
        for y in NODES:
            if y == x:
                continue
            for _ in range(1 if y == CUT else 2):
                inv = Fraction(1, x - y)
                slope += inv
                basis = multiply_linear(basis, -y * inv, inv)
        if x != CUT:
            basis = multiply_linear(basis, 1 + x * slope, -slope)
        result = [u + v for u, v in zip(result, basis, strict=True)]
    den = lcm(*(x.denominator for x in result))
    return [int(x * den) for x in result], den


def bernstein(poly, left, right):
    """Coefficients after x = (left + right*t)/(SCALE*(1+t))."""
    row = [poly[-1]]
    for degree, c in enumerate(reversed(poly[:-1]), 1):
        row = multiply_linear(row, left, right)
        row = [v + c * SCALE**degree * comb(degree, i) for i, v in enumerate(row)]
    return row


def verify(poly, den, moments):
    assert CUT <= (13 - Fraction(351, 2**48))**2
    ends = [int(x * SCALE) for x in (0, *NODES, WEIGHT**2)]
    assert ends == sorted(set(ends)) and den > 0 and len(poly) == DEGREE + 1
    for left, right in zip(ends, ends[1:]):
        target = poly.copy()
        if left >= CUT * SCALE:
            target[0] -= den
        assert min(bernstein(target, left, right)) >= 0
    mass = sum(x * m for x, m in zip(poly, moments, strict=True))
    lower = 1 - Fraction(64 * mass, den * moments[0])
    assert lower >= Fraction(13, 20)
    return ends, lower


def lean_tables(moments):
    """Tables checked by AkitaFilter.momentSum_eq in lean-plan/Filter.lean."""
    scale = [factorial(2 * DEGREE) // factorial(2 * k) for k in range(DEGREE + 1)]
    powers = [[sum(comb(i, j) * (2 * j - i)**(2 * k) for j in range(i + 1))
               * DIM * comb(2 * k, k) * f for k, f in enumerate(scale)]
              for i in range(WEIGHT + 1)]
    elementary = [[scale[0]] + [0] * DEGREE]
    for s in range(1, WEIGHT + 1):
        row = []
        for k in range(DEGREE + 1):
            value = sum((-1)**(i + 1) * sum(powers[i][j] * elementary[s - i][k - j]
                                             for j in range(k + 1)) for i in range(1, s + 1))
            q, r = divmod(value, s * scale[0])
            assert r == 0 and q >= 0
            row.append(q)
        elementary.append(row)
    assert elementary[-1] == [m * 2**WEIGHT * scale[k] * comb(2 * k, k)
                              for k, m in enumerate(moments)]
    return elementary, powers


def emit(file, poly, den, ends, moments, dependency):
    elementary, powers = lean_tables(moments)
    values = {"pos": [max(c, 0) for c in poly], "neg": [max(-c, 0) for c in poly],
              "den": den, "points": ends, "high": ends[ends.index(int(CUT * SCALE)):],
              "radial": [m * 2**WEIGHT for m in moments], "es": elementary, "ps": powers}
    with file.open("w") as out:
        print(f"import {dependency}\n\nnamespace ShellBound\n", file=out)
        for name, value in values.items():
            kind = "ℕ"
            if isinstance(value, list):
                kind = "List (List ℕ)" if isinstance(value[0], list) else "List ℕ"
            print(f"def {name} : {kind} :=\n  {value}\n", file=out)
        print("end ShellBound", file=out)


def check(output=None, dependency="AxMaskLawExact"):
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    moments = unnormalized(DIM, WEIGHT, 0, DEGREE)
    assert moments == shifted(DIM, WEIGHT, 0, DEGREE)
    poly, den = majorant()
    ends, lower = verify(poly, den, moments)
    print(f"{len(moments)} matching moments, {len(ends)-1} intervals, "
          f"inner fraction >= 0.{int(lower * 10**12):012d}")
    if output is not None:
        emit(output, poly, den, ends, moments, dependency)
    return lower


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else None, *sys.argv[2:])
