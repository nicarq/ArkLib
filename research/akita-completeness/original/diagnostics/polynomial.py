"""Finite coefficient arithmetic for the shared setup replay."""

from dataclasses import dataclass

assert __debug__
Q = 2**32 - 99
DEGREE = 128


def _trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def polynomial(data):
    return _trim([x % Q for x in data])


def padded(p, width=DEGREE):
    assert len(p) <= width
    return p + [0] * (width - len(p))


def product(p, r):
    def encode(a):
        assert len(a) <= (1 << 16)
        return int.from_bytes(b"".join(x.to_bytes(10, "little") for x in a), "little")

    if not p or not r:
        return []
    data = (encode(p) * encode(r)).to_bytes(10 * (len(p) + len(r) - 1), "little")
    return _trim(
        [
            int.from_bytes(data[j : j + 10], "little") % Q
            for j in range(0, len(data), 10)
        ]
    )


def subtract(p, r):
    n = len(r)
    return _trim([(a - b) % Q for a, b in zip(p + [0] * n, r)] + p[n:])


def reduced(p, r):
    v = product(p, r)
    assert len(v) < 2 * DEGREE
    return subtract(v[:DEGREE], v[DEGREE:])


def divide(p, r):
    inverse_lead = pow(r[-1], -1, Q)
    p = p.copy()
    a = [0] * (len(p) - len(r) + 1)
    while len(p) >= len(r):
        j = len(p) - len(r)
        b = a[j] = p[-1] * inverse_lead % Q
        for i, x in enumerate(r):
            p[i + j] = (p[i + j] - b * x) % Q
        _trim(p)
    return _trim(a), p


def inverse(p, modulus):
    f, g = modulus, p
    r, s = [], [1]
    while g:
        quotient, h = divide(f, g)
        f, g = g, h
        r, s = s, subtract(r, product(quotient, s))
    assert len(f) == 1
    scale = pow(f[0], -1, Q)
    v = [scale * x % Q for x in r]
    assert divide(product(p, v), modulus)[1] == [1]
    return v


@dataclass
class _Pivot:
    column: int
    row: int
    unit_inverse: list[int]
    value: list[list[int]]
    corrections: list[list[int]]


def _eliminate(basis, y):
    factors = []
    for pivot in basis:
        b = reduced(pivot.unit_inverse, y[pivot.row])
        if b:
            y = [
                subtract(x, reduced(b, e)) for x, e in zip(y, pivot.value, strict=True)
            ]
        assert not y[pivot.row]
        factors.append(b)
    return y, factors


def basis_on(matrix, available):
    def weight(j):
        return sum(bool(row[j]) for row in matrix)

    modulus = [1] + [0] * (DEGREE - 1) + [1]
    basis = []
    for j in sorted(available, key=weight):
        v, corrections = _eliminate(basis, [row[j] for row in matrix])
        for k, value in enumerate(v):
            if value:
                basis.append(_Pivot(j, k, inverse(value, modulus), v, corrections))
                break
        if len(basis) == len(matrix):
            break
    assert sorted(p.row for p in basis) == list(range(len(matrix)))
    return basis


def solve(basis, rhs):
    residual, factors = _eliminate(basis, rhs)
    assert not any(residual)
    result = {}
    for i in reversed(range(len(basis))):
        pivot = basis[i]
        result[pivot.column] = padded(factors[i])
        for j, multiple in enumerate(pivot.corrections):
            factors[j] = subtract(factors[j], reduced(factors[i], multiple))
    return result
