import os
import subprocess
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

import fractional
import response_test
import shift_budget
from polynomial import Q
from shared import _read
from shift_moments import inclusion

assert __debug__
BIN = 1 << 22
DEN = 500 * 65536
SCALE = 1 << 48
UNIT = 1 << 208
SAMPLES = 1 << 18
DEGREE = 7


@cache
def _moments(energy):
    values = [1, 123 * energy]
    for k in range(2, DEGREE + 1):
        values.append(
            123
            * energy
            * ((2 * k - 1) * values[-1] + comb(2 * k - 1, 3) * 131 * 256 * values[-2])
        )
    return tuple(x * DEN ** (DEGREE - k) for k, x in enumerate(values))


def _price(coeff, energy):
    cost = sum(x * y for x, y in zip(coeff, _moments(energy), strict=True))
    return -(-cost * BIN // (DEN**DEGREE * SCALE))


def _controls():
    p = F(123, 500)
    for k in range(32):
        assert F(inclusion(range(k)), 2**98) <= p**k
    assert 15 * p * (1 - 2 * p) >= 1 and 105 * p**3 >= 1
    row = [-16, -8, 1, 2, 6, 0, 4, 9, 3, -7]
    support = list(combinations(range(len(row)), 2))
    values = [
        a * row[i] + b * row[j]
        for i, j in support
        for a, b in product([-1, 1], repeat=2)
    ]
    energy = sum(x * x for x in row)
    for k, bound in enumerate(_moments(energy)):
        assert sum(v ** (2 * k) for v in values) * DEN**DEGREE <= len(
            values
        ) * bound * 256 ** (2 * k)
    for offset in range(5):
        for u, v in product(range(5), repeat=2):
            letters = [u, v, (u + v + offset) % 5, (u + 2 * v) % 5]
            costs = [0, 0, 0, SCALE, 0, 0, 0, 0]
            true = 20000 + sum((i - 2) ** 2 for i in letters)
            split = [
                20000 + 2 * sum((i - 2) ** 2 for i in z)
                for z in (letters[:2], letters[2:])
            ]
            assert 2 * true == sum(split)
            assert 2 * _moments(true)[3] <= sum(_moments(z)[3] for z in split)
            assert _price(costs, true) <= max(_price(costs, z) for z in split)
    for k in (256, 512, 768):
        for n in range(128):
            assert _power_lower(n, k) <= UNIT * F(k + 1, k) ** n
    for size in (1, 2, 3):
        gain = [3, -2, -1, 2]
        tables = list(product(range(4), repeat=size))
        for a in range(4):
            assert 4 * sum(t.count(a) for t in tables) == size * len(tables)
        saved = sum(max(0, sum(gain[i] + gain[-1 - i] for i in t)) for t in tables)
        assert F(saved, 2 * size * len(tables)) <= F(sum(max(0, v) for v in gain), 4)
    assert F(40, 1) * F(3, 100) * F(5, 6) == 1
    assert F(40, 1) * F(37, 1000) < 2 ** (148 - 144)
    assert F(245, 100) + F(1, 256) <= F(24542, 10000)


@cache
def _law(n, sets):
    assert sets in [1, 2, 4] and n in [4, 5]
    a, b = 32 * n // sets, 96 * n // sets
    counts = shift_budget._counts(a, b)
    den = 16 ** (a + b)
    grid = []
    for i in range(0, len(counts), 16):
        count = sum(counts[i : i + 16])
        if count * 2**170 >= den:
            grid.append(((i + 15) * sets, count))
    omitted = 1 - F(sum(count for _, count in grid), den)
    assert 0 <= omitted < F(1, 2**155)
    return grid, den, omitted


def _power_lower(exponent, k):
    assert exponent >= 0
    value, base = UNIT, UNIT + UNIT // k
    while exponent:
        if exponent & 1:
            value = value * base // UNIT
        exponent >>= 1
        base = base * base // UNIT
    return value


def _charge(g, columns, sets, k, credit):
    powers = [UNIT]
    product_bound = UNIT
    omitted = F(0)
    for j, (fixed, *coef) in enumerate(columns):
        grid, den, lost = _law(4 if 80 <= j < 240 else 5, sets)
        omitted += lost
        value = 0
        for v, count in grid:
            exponent = _price(coef, v + fixed)
            while len(powers) <= exponent:
                powers.append(powers[-1] + (powers[-1] + k - 1) // k)
            value += powers[exponent] * count
        product_bound = -(-product_bound * value // (den * UNIT))
    threshold = ((g - credit) * BIN) // 1
    tail = F(product_bound, _power_lower(threshold, k))
    return sets * (tail + omitted) * F(2**32, Q) ** (38400 // sets)


def _energies(work):
    x = _read(work / "third.i8", "b")

    def energy(row, j):
        start = (512 * row + j) * 128
        return sum(v * v for v in x[start : start + 128])

    for j in range(512):
        cap = 224 if 80 <= j < 272 else 0
        known = energy(6, j) if j < 240 else 0
        images = sum(energy(i, j) for i in range(6, 12) if 3312 <= i * 512 + j < 5712)
        yield known + cap, images


def _run(work, seed):
    result = subprocess.check_output(
        [work / "profile", str(seed)],
        text=True,
        cwd=work,
        input=" ".join(map(str, response_test._proxy())),
    )
    lines = result.splitlines()
    g = F(int(lines[0]), SAMPLES)
    columns = [tuple(map(int, row.split())) for row in lines[1:]]
    assert len(columns) == 512 and 0 < g <= 1
    assert all(len(row) == DEGREE + 2 and min(row) >= 0 for row in columns)
    point = 0
    for (fixed, *coef), (cap, images) in zip(columns, _energies(work), strict=True):
        assert fixed == cap
        point += _price(coef, cap + images)
    assert g - F(point, BIN) >= F(1, 20)
    print(
        "seed",
        seed,
        "selected",
        int(g * SAMPLES),
        "rank zero saving down in millionths",
        (g - F(point, BIN)) * 10**6 // 1,
        flush=True,
    )
    for sets, k, mills in [(1, 256, 37), (2, 512, 30), (4, 768, 25), (4, 768, 17)]:
        q = _charge(g, columns, sets, k, F(mills, 1000))
        bits = (q.denominator // q.numerator).bit_length() - 1
        print(
            "sets", sets, "credit in thousandths", mills, "tail bits", bits, flush=True
        )
        if mills != 25:
            assert bits >= 148


if __name__ == "__main__":
    _controls()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        fractional._replay(work)
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++20",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-O3",
                "-ftrapv",
                Path(__file__).with_suffix(".cpp"),
                "-o",
                "profile",
            ],
            cwd=work,
            check=True,
        )
        for seed in [7142, 20260, 97170]:
            _run(work, seed)
