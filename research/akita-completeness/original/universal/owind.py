from functools import cache
from math import factorial

P = 2**16
R = 10**14


def up(a, b):
    return (a + b - 1) // b


@cache
def trig(i):
    assert 0 <= i <= P // 2
    x = i * 314159265358979 // P
    v = sum(
        (-1) ** j * x ** (2 * j + 1) // (R ** (2 * j) * factorial(2 * j + 1))
        for j in range(8)
    )
    return v, v + 200000


def cost(j):
    n = 16**j
    t = 0
    for r in range(1, 16):
        a = trig(min(r, 16 - r) * P // 16)[0]
        if n == 1:
            k = (99 * r) % 16
            b = min(R, trig(min(k, 16 - k) * P // 16)[1])
            t += up(R**2 * (R + 15 * b), 2 * a * a)
            continue
        h = 0
        while h < n // 2:
            width = min(n // 2 - h, 1 + min(n // P, h // 200))
            v = 16 * h + r
            z = (99 * v) % (16 * n)
            u = min(z, 16 * n - z)
            b = min(R, trig(up(P * u, 16 * n))[1] + up(312 * R * (width - 1), n))
            w = trig(P * v // (16 * n))[0] if v * P >= 1024 * n else 0
            x = 314159265358979 * v // (16 * n)
            if x < R:
                w = max(w, x - up(x**3, 6 * R**2))
            assert w > 0
            t += up(width * R**2 * (R + 15 * b), n * a * w)
            h += width
    return up(t, R)


if __name__ == "__main__":
    print([cost(i) for i in range(8)])
