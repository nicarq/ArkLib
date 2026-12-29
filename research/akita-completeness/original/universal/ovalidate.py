from functools import cache
from math import factorial

from omodel import model

S = 10**10
U = 2**18


@cache
def cos(i):
    x = i * 62831853071 // U
    return sum(
        (-1) ** j * S * x ** (2 * j) // (S ** (2 * j) * factorial(2 * j))
        for j in range(13)
    )


def tr(i):
    w = i % U
    return cos(min(w, U - w))


def valid(i):
    base, c = model(i)
    y = 512 if i < 3 else 0
    n = 15 if i == 1 else 24 if i > 1 else 0
    a, b = ((3, 16), (99, 256), (99, 4096), (0, 1))[i]
    g, h = ((0, 1), (15, 32), (1, 2), (513, 1000))[i]
    u = 2 * y if y else 1
    if i == 0:
        y = 547
    m = max(1, n)
    err = 5 * sum(abs(z) * (j * b + k * a) ** 2 for k, j, z in c) // (b * u) ** 2 + 1
    if i > 1:
        err += (
            5 * sum(abs(z) * (2 * g * k) ** 2 for k, j, z in c) // (16 * h * m) ** 2 + 1
        )
    err += sum(abs(z) for k, j, z in c) * 50 // 1000000 + 1
    best = 10**40
    for d in range(9):
        for l in range(n + 1):
            start = [
                (k * (d * m * h + (2 * l - n) * g) * U) // (16 * h * m) for k, j, z in c
            ]
            for t in range(-y, y + 1):
                v = sum(
                    z * tr(w + (j * b + k * a) * t * U // (u * b))
                    for w, (k, j, z) in zip(start, c)
                )
                best = min(best, base + v // S - 1000 * (8 - d) ** 2)
    return best, err


if __name__ == "__main__":
    for i in range(4):
        print(i, valid(i), flush=True)
