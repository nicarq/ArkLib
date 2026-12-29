import os
import random
import subprocess
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

import balance
import balance_bound as fourier
import dense
import dense_law
import physical
from polynomial import Q
from shared import _digest, _read

assert __debug__
HERE = Path(__file__).resolve().parent
WORD = 452176661249311119162533500943612291754
THIRD = "27dd7d6f6420c786f351f870b4c0cd5de2af772facb7fba7ceb7e9479c3bf469"
D = fourier.D
FREQ = fourier.FREQ
CUTS = (*range(3, 19), 62)
RANKS = sum(comb(n, k) for n, k, _ in dense_law.CYLINDERS)
MASS = F(RANKS, 2**98)


def _replay(work):
    physical.build(HERE.parent, work, HERE / "dense.cpp")
    setup, request = dense.fixture()
    data = request.split()
    mask = physical.later(WORD)
    taps = [i for i, x in enumerate(mask) if x]
    assert (
        physical.word_from_support(
            taps,
            sum(1 << i for i, j in enumerate(taps) if mask[j] < 0),
        )
        == WORD
    )
    data[-5 * 128 : -4 * 128] = list(map(str, mask))
    request = " ".join(data)
    original = dense.replay(work, setup, request)
    cert = dense.directions(work)
    rng = random.Random(387)
    target = [rng.randrange(Q) for _ in range(38400)]
    for k, row in dense.lift(cert, original, target).items():
        for i, v in enumerate(row):
            setup[k * 128 + i] = (setup[k * 128 + i] + v) % Q
    assert dense.replay(work, setup, request).tolist() == target
    assert _digest(work / "third.i8") == THIRD
    x = _read(work / "third.i8", "b")
    z = [
        sum(x[(512 * h + j) * 128 + i] ** 2 for h in range(6) for i in range(128))
        for j in range(512)
    ]
    print("response sum", sum(z), "peak", max(z), "digest", THIRD, flush=True)
    assert sum(z) == 21887293 and max(z) == 52132


@cache
def _grid_spectrum(keys):
    encoded = sum(dense_law.image(key, 31) for key in keys)
    weights = [
        int.from_bytes(v, "little")
        for v in _blocks(encoded.to_bytes(50 * 993, "little"), 50)
    ]
    assert sum(weights) == RANKS * 2**279 and weights == weights[::-1]
    scale = 2 ** (98 + 279)

    def at(h):
        return (
            sum(w * fourier.fixed(2 * h * (i - 496)) for i, w in enumerate(weights))
            // scale
        )

    values = [at(0), *[at(h) for h in range(1, 1024, 2)]]
    assert all(10000 * (abs(x) + 3) < D for x in values[1 + len(FREQ) :])
    return values[: 1 + len(FREQ)]


def _blocks(v, n):
    return [v[i : i + n] for i in range(0, len(v), n)]


def _phases():
    dense_law.check_transitions()
    laws = [_grid_spectrum(dense_law.grid_key(r)) for r in range(128)]
    return "".join(
        row + " ".join(map(str, values)) + "\n"
        for row, values in zip(
            fourier.rows([0, *FREQ]), zip(*laws, strict=True), strict=True
        )
    )


def _compile(work):
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            "-ftrapv",
            "-Wall",
            "-Wextra",
            "-Werror",
            HERE / "fractional.cpp",
            "-o",
            "grid",
        ],
        cwd=work,
        check=True,
    )


def _evaluate(work, phases, t):
    result = subprocess.check_output(
        [work / "grid", str(t)], input=phases, text=True, cwd=work
    )
    (work / f"gate{t}").write_text(result)
    print("cut", t, flush=True)


def _run(work):
    _replay(work)
    _compile(work)
    phases = _phases()
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(lambda t: _evaluate(work, phases, t), CUTS))


@cache
def _error():
    assert tuple(FREQ) == tuple(range(1, 40, 2))
    err = fourier.error_bound()
    lost = sum(F(1, h * 10000**4) for h in range(41, 1024, 2))
    return 1024 * (
        lost + sum(abs(fourier.coefficient(h)) * err + F(1, D) for h in FREQ)
    )


def _charges(work, t, bare=False):
    assert not bare or t == 62
    mass = F(1) if bare else balance.gate(comb(126, 31), 63, t)
    lines = [
        tuple(map(int, line.split()))
        for line in (work / f"gate{t}").read_text().splitlines()
    ]
    assert len(lines[0]) == 2 and all(len(row) == 1024 for row in lines[1:])
    assert abs(F(lines[0][int(bare)], 128 * D) - mass * MASS**5) < fourier.error_bound()
    costs = []
    for j in range(0, 512, 8):
        n = 4 if 80 <= j < 240 else 5
        start = 512 * int(bare) + j
        z = 512 * mass * MASS**n
        for h, row in zip(FREQ, lines[1:], strict=True):
            z -= fourier.coefficient(h) * F(sum(row[start : start + 8]), D)
        costs.append(z)
    return mass, costs


def _shell(low, high):
    mass = high[0] - low[0]
    assert mass > 0
    density = F(16 * (2**28 - 99), Q) ** 640
    assert density > F(9997, 10000)
    costs = sorted(
        max(0, y - x - 2 * _error()) * density / (2 if i < 34 else 1)
        for i, (x, y) in enumerate(zip(low[1], high[1], strict=True))
    )
    return mass, costs


def _optimize(work):
    values = {t: _charges(work, t) for t in CUTS}
    bounds = [_shell(values[t - 1], values[t]) for t in range(4, 19)]
    bounds.append(_shell(values[62], _charges(work, 62, True)))
    free = values[3][0] + values[62][0] - values[18][0]
    assert sum(g for g, _ in bounds) + free == 1
    print("unpriced mass up in millionths", -(-free * 10**6 // 1))
    print("shell, mass up, lower costs at 0/6/12 omissions in millionths")
    for t, (mass, v) in zip([*range(4, 19), "outside"], bounds, strict=True):
        print(
            t,
            -(-mass * 10**6 // 1),
            *[sum(v[: 64 - k]) * 10**6 // 1 for k in (0, 6, 12)],
        )
    for k in range(65):
        upper = free + sum(max(0, mass - sum(v[: 64 - k])) for mass, v in bounds)
        if k % 3 == 0 or k == 11 or upper > F(24, 1000):
            print("omitted", k, "saving up in millionths", -(-upper * 10**6 // 1))
        if upper > F(24, 1000):
            return k - 1
    raise AssertionError("zero images must give no certificate")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        _run(work)
        assert _optimize(work) == 11
