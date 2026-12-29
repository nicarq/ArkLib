import hashlib
import sys
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(1, str(HERE.parents[1]))
from history import DEGREE, complete, correlations, recover
from tables import SCALE, build, direct_check

CAP = 776026197
BLOCKS = 8
TILT = Q(433, 2_000_000_000)
SHELL = Q(13, 20)
BOUND = Q(145, 10**15)


def conjugate(x):
    return x[0], -x[1]


def hermitian_det_lower(a):
    size = len(a)
    assert all(a[i][j] == conjugate(a[j][i]) for i in range(size) for j in range(size))
    prior = 1
    for k in range(size):
        pivot, imag = a[k][k]
        if pivot <= 0 or imag:
            raise ArithmeticError("positive leading minor required")
        for i in range(k + 1, size):
            x, y = a[i][k]
            for j in range(k + 1, size):
                z, w = a[k][j]
                u, v = a[i][j]
                real, er = divmod(pivot * u - x * z + y * w, prior)
                imag, ei = divmod(pivot * v - x * w - y * z, prior)
                assert not er and not ei
                a[i][j] = real, imag
        prior = pivot
    return prior


def spectral_minor(corr, trig, radius, k, coefficient, size):
    scale = SCALE * coefficient.denominator
    matrix = [[None] * size for _ in range(size)]
    delta = [0] * size
    for (i, j), row in corr.items():
        values = list(row)
        if i == j:
            values[0] = 0
        re, im = [
            coefficient.numerator
            * sum(x * axis[(k * t) % (2 * DEGREE)] for t, x in enumerate(values))
            for axis in trig
        ]
        if i == j:
            re += scale
            im = 0
        matrix[i][j] = re, im
        matrix[j][i] = re, -im
        error = 2 * radius * abs(coefficient.numerator) * sum(map(abs, values))
        delta[i] += error
        if i != j:
            delta[j] += error
    for i in range(size):
        matrix[i][i] = matrix[i][i][0] - delta[i], 0
    return Q(hermitian_det_lower(matrix), scale**size)


def determinant_cost(corr, coefficient, size, limit):
    trig, radius = build(DEGREE)
    direct_check(DEGREE, trig, radius)
    assert radius == 1
    low = Q(1)
    for k in range(1, DEGREE, 2):
        low *= spectral_minor(corr, trig, radius, k, coefficient, size)
    assert low > 0 and low**31 * limit**DEGREE > 1
    return low


def check():
    first, u = recover()
    full = complete(first, u)
    digest = hashlib.sha256(bytes(v % 256 for v in full)).hexdigest()
    assert digest == "6e79d049439eab7e21dd459e49b6f989e5db9f7acadc590b09564167e540a73f"
    print("Packed S4 SHA-256", digest)
    corr = correlations(BLOCKS, 256, full)
    energies = [corr[i, i][0] for i in range(BLOCKS)]
    assert sum(energies) == sum(v * v for v in full) == 31228728
    gap = 31 * sum(energies) - CAP
    assert gap == 192064371
    print("Energies", energies, "gap", gap)
    cost = 5275
    low = determinant_cost(corr, 2 * TILT, BLOCKS, cost)
    print(
        "Product of 64 determinant lower bounds, rounded down in units of 1e-18",
        int(low * 10**18),
    )
    rate = TILT * gap
    exp_upper = 1 / sum(rate**j / factorial(j) for j in range(120))
    price = exp_upper * cost / SHELL**BLOCKS
    assert price < BOUND
    assert 4096 * BOUND < Q(6, 10**10)
    print("Cost <", cost, "one-attempt pass probability <", BOUND)
    print("Chance of exhausting 4096 attempts > 0.9999999994 at this one ideal history")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check()
