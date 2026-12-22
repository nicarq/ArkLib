from fractions import Fraction as F
from math import ceil, isqrt
from subprocess import run

from spectrum import B, N, S, q, tables


def endpoints(sine):
    curve = sum(i * i for i in range(1, 16)) + 15 * 16**2
    assert 40 * curve * S < 8 * N * N
    for j in range(N // 2 + 1):

        def component(shift, j=j):
            return (
                sum(sine[(2 * i * j + shift) % (2 * N)] for i in range(1, 16))
                - 15 * sine[(32 * j + shift) % (2 * N)]
            )

        square = component(0) ** 2 + component(N // 2) ** 2
        upper = isqrt(square) + 1 + 4 * 30
        yield min(15 * S, (S * upper + 2 * B - 1) // (2 * B))


def main():
    output = run(
        ["./mass", "--linear"],
        input=tables(lambda s: list(endpoints(s))),
        capture_output=True,
        check=True,
    )
    print(output.stdout.decode(), end="")
    lines = output.stdout.splitlines()
    assert len(lines) == 8
    total = 0
    for j, line in enumerate(lines):
        plane, size, v = map(int, line.split())
        assert plane == j and size == q // 2
        cost = F(2 * v, 1 << 46) + F(99 * 15, 2 * q)
        rounded = ceil(1000 * cost)
        total += F(4 * rounded**2, 8 * 85 * 10**6)
        print(j, "milli", rounded)
    print("mean square normalized bound", ceil(total))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
