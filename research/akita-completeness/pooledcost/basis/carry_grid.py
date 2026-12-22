from functools import cache
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parents[2] / "earlierenergy"))
from middle_grid import B, K, grid, power, rate_coefficients, sini, up

KNOTS = (0, 6, 12, 18, 23)


@cache
def profiles():
    phi = [B] + [
        min(B, up(B * max(map(abs, sini(16 * j))), 8 * sini(2 * j)[0])) if j % 16 else 0
        for j in range(1, 128)
    ]
    a = {r: rate_coefficients(r) for r in range(1, 9)}
    powers = [B] * 128
    terms = []
    for n in range(1, 129):
        powers = [up(x * y, B) for x, y in zip(powers, phi, strict=True)]
        rows = [[powers[k * j % 128] for j in range(65)] for k in K]
        for r in range(up(n, 16), min(n, 8) + 1):
            values = [
                min(B, up(sum(x * y for x, y in zip(row, a[r], strict=True)), B))
                for row in rows
            ]
            terms.append((n, r, values))
    return terms


def kernels(weight):
    for n, r, values in profiles():
        yield n, r, [power(x, weight, r * n) for x in values]


def main():
    assert __debug__
    for j in KNOTS:
        weight = (44 - j) * 101 + max(0, 12 - j) * 23
        print(j, weight, grid(kernels(weight)), flush=True)


if __name__ == "__main__":
    main()
