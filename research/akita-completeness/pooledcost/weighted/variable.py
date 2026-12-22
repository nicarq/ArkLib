from collections import Counter
from fractions import Fraction as F
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions to check the probability bounds.")

DENSITY = F(201, 200)
MASS = F(9999999, 10000000)
Q = 2**32 - 99
REFERENCE = 213500
SLOPE = F(158508031726368207, 5242880000000000000)
BANDS = (
    (5, 364425229, 284329, 128645171, 398618726),
    (4, 212949401, 147959, 66379242, 229242807),
    (5, 156335912, 140041, 64979540, 175914465),
    (5, 149991891, 134074, 62606658, 169022237),
)


def constant_probability():
    divisor = sum(8**j for j in range(6))
    periods = {divisor // gcd(x, divisor) for x in range(1, 65)}
    assert min(periods) == 657 and all(x % 2 for x in periods)
    count = 31 * 1024
    coefficients = [1]
    for j in range(count // 2):
        weight, rem = divmod(coefficients[-1] * (count - j), j + 1)
        assert rem == 0
        coefficients.append(weight)
    coefficients.extend(coefficients[-2::-1])
    assert sum(coefficients) == 2**count
    for h in sorted(periods):
        largest = max(sum(coefficients[r::h]) for r in range(min(h, count + 1)))
        assert 222 * largest < 2**count
        print(
            "modulus, largest residue in ppb rounded up",
            h,
            -(-(largest * 10**9) // 2**count),
        )
    assert 64 * 1024 * (31 + 2 * 10) * 2 < Q
    assert F(2**32, Q) < DENSITY
    centered = [F(2 * x**2 - 43, 2) for x in range(-8, 8)]
    assert max(centered) == F(85, 2) and min(centered) == -F(43, 2)
    assert sum(centered) == 0 and sum(z**2 for z in centered) == 16 * F(1513, 4)
    assert DENSITY * F(1513, 4) + F(85, 2) ** 2 / 222 + F(11 * 1200**2, Q**4) < 20**2
    assert all(
        {(256 * i + j) % 30 for j in range(256)} == set(range(30)) for i in range(60)
    )
    print("minimum modulus, early cell norm", min(periods), 224 * 20)


def tangent():
    rate = F(1480 * 1580**3, 1600**4 * 480**3)
    a = F(2424, 3710)
    c = 14 + 90 * a
    y = 702
    assert SLOPE == rate * (4 * a * y**3 + 3 * c * y**2) * F(371, 100000)
    x = F(371, 100000) * REFERENCE - 90
    assert rate * (a * y + c) * y**3 + SLOPE * F(100000, 371) * (x - y) > 1480
    num, den = rate.as_integer_ratio()
    slope, unit = SLOPE.as_integer_ratio()
    for u in range(60 * 14336 + 1):
        k = 14 * 10**6 + 2424 * u
        d = max(0, 1286 * u - 104 * 10**6)
        target = 1480 * unit + slope * (u - REFERENCE)
        assert num * k * (k + d) ** 3 * unit >= target * den * 10**24
    print("tangent verified on integers", 0, 60 * 14336)


def geometry(j):
    h = 171 * (j - 2) % 512
    positions = list(range(h, 30720, 512))
    assert (3 * h + 2) % 512 == j and len(positions) == 60
    early = sum(12288 <= z < 12288 + 60 * 32 for z in positions)
    n = sum(14368 <= z < 29760 or z < 12288 and z // 16 % 3 == 0 for z in positions)
    assert sum(z < 12288 and z // 16 % 3 == 1 for z in positions) == 8
    assert n in (38, 39) and early in (3, 4)
    return n, early


def margin(mass, threshold, deficit, early_deficit, guarantee):
    moment = F(27 * 74125360509, 256 * threshold**3)
    assert threshold * (DENSITY - mass) + DENSITY * moment + F(1, 1000) < deficit
    assert (
        224 * (F(85, 2) * (DENSITY - mass) + F(43, 444) + F(11 * 1200, Q**4))
        < early_deficit
    )
    parts = [F(0)] * 4
    inventory = Counter()
    for j in range(512):
        band = int(j >= 80) + int(j >= 240) + int(j >= 272)
        m, b, slope, spread, norm = BANDS[band]
        n, early = geometry(j)
        inventory[n, early] += 1
        weight = m * (b * mass - slope * (1 + deficit))
        slack = 4816 * (n + early + 8) - REFERENCE
        assert weight > 0 and slack > 0
        fluctuation = 1378 + 6 * 563 + (n - 24) * 398 + early * 4480
        parts[band] += (
            weight * slack
            - m * b * (n * deficit + early * early_deficit)
            - m * spread * fluctuation
            - m * norm * 8 * 1057
        )
    print("retained mass, count histogram", mass, sorted(inventory.items()))
    print("margin floors by band", *(v // 1 for v in parts))
    assert sum(parts) > guarantee * 10**12


def main():
    constant_probability()
    tangent()
    margin(MASS, 1470, 10, 70, 3074)
    assert MASS - F(51, 1000) >= F(94872, 100000)
    margin(F(94872, 100000), 806, 61, 558, 33)
    assert SLOPE * 3074 * 10**12 > 109 * 850 * 10**9
    print("probability above 51/1000, excess above 109")


if __name__ == "__main__":
    main()
