import itertools
from array import array
from fractions import Fraction as F
from math import factorial
from subprocess import run

Q = 1 << 32
q = Q - 99
N = 1 << 18
B = 1 << 34
PI = 3141592653589793238
UNIT = 10**18
S = 1 << 14


def tables(linear_endpoints=None):
    def arctan(x, n):
        return sum(F((-1) ** j, (2 * j + 1) * x ** (2 * j + 1)) for j in range(n))

    assert PI < UNIT * (16 * arctan(5, 20) - 4 * arctan(239, 21))
    assert UNIT * (16 * arctan(5, 21) - 4 * arctan(239, 20)) < PI + 1
    assert B * (F(1, UNIT) + F(8, 5) ** 21 / factorial(21)) < 1
    scale = N * UNIT
    const = factorial(19)
    coeffs = [
        (-1) ** j * (const // factorial(2 * j + 1)) * scale ** (18 - 2 * j)
        for j in range(10)
    ]
    row = []
    for i in range(N // 2 + 1):
        z = PI * i
        val = coeffs[-1]
        for x in reversed(coeffs[:-1]):
            val = x + val * z * z
        row.append(val * B * z // (const * scale**19))
    assert row[0] == 0 and row[-1] + 2 >= B
    assert min(row[1:]) > 0
    sine = row[:-1] + row[:0:-1]
    sine += [-s for s in sine]
    assert len(sine) == 2 * N

    def ceil(a, b):
        return -(-a // b)

    assert (PI + 1) ** 2 < 10 * UNIT**2
    assert 40 * sum(i * i for i in range(-49, 50)) * S < 4 * N * N
    assert 10 * sum(i**3 for i in range(1, 16, 2)) * S < 4 * N * N

    def interpolate(values, maximum):
        return [min(maximum * S, max(a, b) + 1) for a, b in itertools.pairwise(values)]

    t = [99 * S]
    for j in range(1, N // 2 + 1):
        t.append(ceil(S * (abs(sine[99 * j % (2 * N)]) + 2), sine[j]))
    t = interpolate(t, 99)
    if linear_endpoints is not None:
        y = interpolate(linear_endpoints(sine), 15)
    else:
        y = []
        for j in range(N // 2 + 1):
            num = sum(i * sine[i * j % (2 * N)] for i in range(1, 16, 2))
            y.append(ceil(S * (abs(num) + 128), B))
        y = interpolate(y, 64)
    x = [ceil((1 << 18) * j * B, N * sine[j]) for j in range(1, N // 2 + 1)]
    assert max(x) < 1 << 18
    assert max(t) * max(y) < 2**45
    assert (B, N, S) == (1 << 34, 1 << 18, 1 << 14)
    return array("q", sine).tobytes() + array("I", t + y + x).tobytes()


def main():
    output = run(["./mass"], input=tables(), capture_output=True, check=True)
    print(output.stdout.decode(), end="")
    lines = output.stdout.splitlines()
    assert len(lines) == 8
    for j, line in enumerate(lines):
        plane, size, v = map(int, line.split())
        assert plane == j and size == q // 2
        cost = F(2 * v, 1 << 46) + F(99 * 85, 2 * q)
        print(j, "milli", -(-1000 * cost // 1))


if __name__ == "__main__":
    main()
