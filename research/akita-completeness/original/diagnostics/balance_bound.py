import argparse
import os
import subprocess
from fractions import Fraction as F
from functools import cache
from math import comb, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

import balance
import dense
from shared import _read

assert __debug__
D = 1 << 54
S = 1 << 160
FREQ = range(1, 40, 2)
HERE = Path(__file__).resolve().parent


@cache
def cosine(k):
    k %= 4096
    if not k:
        return S, S
    if k > 2048:
        return cosine(4096 - k)
    if k > 1024:
        a, b = cosine(2048 - k)
        return -b, -a
    if k == 1024:
        return 0, 0
    lo, hi = cosine(2 * k)
    return isqrt(S * (S + lo) // 2), isqrt(S * (S + hi) // 2) + 1


def fixed(k):
    lo, hi = cosine(k)
    a = lo * D // S
    assert max(a * S - lo * D, hi * D - a * S) <= 2 * S
    return a


def rows(freq):
    for h in freq:
        z = [
            v
            for a in range(-16, 17)
            for v in (fixed(2 * h * a), fixed(1024 - 2 * h * a))
        ]
        yield " ".join(map(str, [h, *z])) + "\n"


def alias():
    r = F(33, 32)
    a = (r**16 + r**-16) / 2 - 1
    probability = (
        2
        * r ** (-1520)
        * F(comb(128, 31), 2**98) ** 12
        * (1 + a * F(14336, 128 * 256)) ** (31 * 12)
    )
    assert probability < F(6, 10**10)
    return probability


def check_shortcuts():
    cut = [(126, 31), (122, 30), (121, 29), (114, 28)]
    assert F(comb(128, 31), 2**98) * F(81, 100) ** 31 < F(1, 400)
    residual = 1 - sum(F(comb(n, k), 2**98) for n, k in cut)
    assert 0 <= residual < F(4, 10**5)
    signed = residual + sum(
        F(3**k, 2**98) * (1 + F(2 * (64 + 128 - n), 3 * n) + F(1, 9)) ** ((n + 1) // 2)
        for n, k in cut
    )
    assert signed < F(1, 400)


def omitted(hist, h):
    values = [fixed(2 * h * v) for v in range(17)]

    def small(cell):
        return (
            100 * (sum(n * abs(v) for n, v in zip(cell, values, strict=True)) + 256)
            <= 81 * 128 * D
            or abs(sum(n * v for n, v in zip(cell, values, strict=True))) + 256
            <= 64 * D
        )

    return all(sum(map(small, column)) >= 4 for column in hist)


def coefficient(h):
    a, b = cosine(33 * h)
    c, d = cosine(1024 - h)
    assert c > 0
    x = F((-1) ** (h // 2) * a, 1024 * c)
    assert abs(x) <= F(1, h)
    for m in (a, b):
        for n in (c, d):
            assert abs(F((-1) ** (h // 2) * m, 1024 * n) - x) < F(1, D)
    return x


def error_bound():
    phase = F(3, D)
    rounding = F(3, D)
    block = F(0)
    for _ in range(63):
        block = (1 + phase) * block + phase + 32 * rounding
    assert block < F(6400, D)
    pair = 2 * block + block**2 + F(1, D)
    assert pair < F(13000, D)
    join = (1 + pair) ** 2 - 1 + F(70, D)
    assert join < F(27000, D)
    suffix = 126 * F(4, D)
    total = F(0)
    for _ in range(30):
        total += suffix + F(6, D)
    assert total < F(16000, D)
    assert (1 + F(27001, D)) ** 12 - 1 < F(330000, D)
    return F(330000, D)


def prepare(work):
    check_shortcuts()
    x = _read(work / "third.i8", "b").tolist() + [0] * (240 * 128)
    assert len(x) == 12 * 512 * 128 and max(map(abs, x)) <= 16
    cells = [x[i : i + 128] for i in range(0, len(x), 128)]
    energy = [sum(v * v for v in c) for c in cells]
    assert max(energy) <= 14336
    assert [j for j, v in enumerate(energy[3072:3312]) if v > 224] == [200]
    rows_abs = [tuple(map(abs, c)) for c in cells[3072:]]
    hist = [
        [[c.count(v) for v in range(17)] for c in rows_abs[j::512]] for j in range(512)
    ]
    freq = [*FREQ, *[h for h in range(41, 1024, 2) if not omitted(hist, h)]]
    print("positive frequencies retained", len(freq), flush=True)
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            "-ftrapv",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(HERE / "balance.cpp"),
            "-o",
            "score",
        ],
        cwd=work,
        check=True,
    )
    return freq


def evaluate(work, freq, limit):
    out = subprocess.check_output(
        [work / "score", str(limit)],
        input="".join(rows([0, *freq])),
        text=True,
        cwd=work,
    )
    lines = [list(map(int, line.split())) for line in out.splitlines()]
    gate = balance.gate(comb(126, 31), 63, limit)
    error = error_bound()
    mass, full = lines[0]
    assert abs(F(mass, 128 * D) - gate) <= error and abs(F(full, 128 * D) - 1) <= error
    cost = [65536 * gate / 2, F(32768)]
    bound = 65536 * alias()
    for h, line in zip(freq, lines[1:], strict=True):
        assert len(line) == 1024
        k = coefficient(h)
        bound += 65536 * (abs(k) * error + F(1, D))
        for i in (0, 1):
            cost[i] -= k * F(sum(line[i * 512 : i * 512 + 512]), D)
    bound += 65536 * sum(F(1, h * 400**4) for h in range(1, 1024, 2) if h not in freq)
    return cost, bound, gate


def verify(work, freq, limit):
    cost, bound, gate = evaluate(work, freq, limit)
    print(
        "limit",
        limit,
        "lower score x10^9",
        (gate - cost[0] - bound) * 10**9 // 1,
        flush=True,
    )
    for name, v in zip(["balance", "bare"], cost, strict=True):
        print(
            name,
            "enclosure x10^9",
            int((v - bound) * 10**9),
            1 + int((v + bound) * 10**9),
        )
    assert bound < F(1, 10000)
    assert cost[1] - bound > 1
    if limit != 6:
        return gate - cost[0], bound
    assert gate - cost[0] - bound > F(36, 1000)
    print("grouped admission lower bound exceeds .036", flush=True)
    return gate - cost[0], bound


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--compare", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        dense.run(work, 0, 0)
        freq = prepare(work)
        score, err = verify(work, freq, 6)
        if args.compare:
            for t in (4, 5, 7, 8):
                other, gap = verify(work, freq, t)
                assert other + gap < score - err
