from cmath import exp
from math import pi, sin
from random import Random

from blocks import M, N, S, cos_upper, length_bounds, phase_envelope, q


def centered(x):
    return (x + q // 2) % q - q // 2


def phase(x):
    return exp((2j * pi / q) * centered(x))


def digit(z, length):
    return length / 16 if z == 0 else abs(sin(z * length) / (16 * sin(z)))


def norm(z):
    return max(digit(z, d) + digit(z, 16 - d) for d in range(17))


def direct(coeff, addend, carry):
    a, b, t = coeff
    sums = [[0j] * 2 for _ in range(2)]
    for x in range(256):
        y = x + addend + carry
        low = (x % 16 + addend % 16 + carry) // 16
        sums[low][y // 256] += (
            phase(
                a[0] * (x % 16)
                + a[1] * (x // 16)
                + b[0] * (y % 16)
                + b[1] * (y // 16 % 16)
                + t * x
            )
            / 256
        )
    return sums


def check():
    rng = Random(37126)
    signs = [1, -1]
    near = q // 16
    seen = [0, 0]
    centers = 0
    full = 0
    margin = 2e-12
    for index in range(52):
        b = [rng.randrange(q) for _ in range(2)]
        t = rng.randrange(q)
        values = [0, 1, near, near + 1, q // 2]
        theta = [
            s * rng.randrange(near) for s in [rng.choice(signs), rng.choice(signs)]
        ]
        if index < 25:
            theta = [values[index // 5], -values[index % 5]]
        a = [centered(theta[i] - b[i] - 16**i * t) for i in range(2)]
        x, y = [abs(angle) * pi / q for angle in theta]
        z = phase(b[1] - 16 * b[0] + 8 * theta[0]) * exp(-1j * pi * theta[1] / q)
        near_both = max(map(abs, theta)) <= near
        if near_both:
            ell = abs(2 * b[1] - 32 * b[0] + 16 * theta[0] - theta[1]) % (2 * q)
            cell = min(ell, 2 * q - ell) * M // q
            upper = max(0, cos_upper(cell, M))
            assert upper / S + margin >= max(0, z.real)
            i = abs(theta[0]) * 16 * N // q
            grid = phase_envelope(length_bounds(i), upper) / S
        for r in range(256):
            for e in range(2):
                first, second = direct((a, b, t), r, e)
                seen[int(near_both)] += 1
                total = sum(abs(u + v) for u, v in zip(first, second))
                assert total <= norm(x) * norm(y) + margin
                if near_both:
                    for u, v in zip(first, second):
                        if min(abs(u), abs(v)) > 1e-9:
                            assert abs(z * u * abs(v) - v * abs(u)) < margin
                            centers += 1
                    d = 16 - r % 16 - e
                    p, w = digit(x, d), digit(x, 16 - d)
                    exact = 0.9 * abs(p + w * z) + 0.1 * (p + w)
                    assert total <= exact * norm(y) + margin
                    assert exact <= grid + margin
                    full += int(total < (p + w) * norm(y) - 0.01)
    assert centers > 10000 and full > 1000
    print("direct carry sums far and near", *seen)
    print("nonempty relative phases", centers)
    print("strict gains over separate carries above 0.01", full)


def central():
    result = [1]
    for _ in range(16):
        step = [0] * (len(result) + 7)
        for j, v in enumerate(result):
            for d in range(8):
                step[j + d] += v
        result = step
    assert sum(result) == 8**16
    assert result[56] == max(result)
    assert (10**12 * result[56] + 8**16 - 1) // 8**16 == 43105538522
    print("independent central count", result[56])


if __name__ == "__main__":
    central()
    check()
