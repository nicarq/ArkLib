import json
import sys
from fractions import Fraction as F
from math import ceil, comb, factorial
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve()
Q = 2**32 - 99
T = F(251, 250)
A = (233759, 78931, 48605, 36117, 29641, 25980, 23943, 23023)
WEIGHTS = A + tuple(reversed(A))
THETA = F(44, 1000)
RHO = F(2**32, Q) * (1 + F(9, Q**3))
GRID = 2**192


def up(x):
    return F(ceil(x * GRID), GRID)


def cosh_bound(x):
    assert 0 <= x < 1
    n = 16
    left = sum(x ** (2 * i) / factorial(2 * i) for i in range(n))
    return up(left + x ** (2 * n) / factorial(2 * n) / (1 - x * x))


def exp_neg(x):
    assert x >= 0
    return up(F(1, sum(x**i / factorial(i) for i in range(256))))


def segments(length, size, count):
    ans = []
    for k in range(size, 0, -1):
        if not count:
            break
        n = max(i for i in range(k, length + 1) if comb(i, k) <= count)
        ans.append((n, k, comb(n, k)))
        count -= comb(n, k)
    assert count == 0
    return ans


def flatness(weights):
    n = len(weights)
    corr = [
        sum(
            a * weights[(i + d) % n] * (-1) ** ((i + d) // n)
            for i, a in enumerate(weights)
        )
        for d in range(n)
    ]
    return F(sum(map(abs, corr)), sum(weights) ** 2)


def estimate(factor, bound):
    t = THETA
    h = cosh_bound(t * bound)
    one = 0
    for n, k, count in segments(128, 31, 2**98):
        base = 1 + (h - 1) * min(1, 128 * factor / n)
        one += count * h ** (31 - k) * base**k
    one = up(one / 2**98)
    return up(2 * exp_neg(5 * 273 * t) * one**110)


def schedule():
    rows = json.loads((ROOT / "witness/input/fp32_dense.aks").read_text())["rows"]
    (spec,) = [
        o["schedule"]
        for o in rows
        if o["schedule"]["root"]["input_witness_len"] == 2**30
    ]
    for j, p in enumerate([spec["root"]] + spec["recursive_folds"][:3]):
        assert p["params"]["witness_chunk"]["num_chunks"] == 1
        (g,) = p["params"]["groups"]["entries"]
        d = g["opening"]
        a = g["profile"]
        assert a["blocks"]["live_blocks"] == [1024, 110, 30, 12][j]
        assert a["inner"]["matrix"]["input_width"] == [2560, 256, 1024, 512][j]
        assert (2 ** d["log_basis_open"], d["num_digits_fold"]) == [
            (8, 6),
            (16, 3),
            (16, 3),
            (32, 2),
        ][j]
        assert d["fold_challenge_config"] == {
            "count_pm1": 31,
            "count_pm2": 10 if j == 0 else 0,
        }
        if j == 1:
            assert d["num_digits_open"] == 8
            assert (
                d["opening_method"]["SubringCoefficientPacking"][
                    "challenge_subring_dimension"
                ]
                == 128
            )
    proof = (
        (ROOT / "refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")
    )
    assert proof[0] == "fp32_dense" and proof[5] == "73231"
    print("schedule size", proof[5])


def placement():
    rows = []
    for b in range(12):
        choices = [
            j
            for j in range(256)
            if 1024 * b <= 48 * j and 48 * (j + 1) <= 1024 * (b + 1)
        ]
        assert len(choices) >= 20
        rows.append(choices[0])
    print("L1 full columns", rows)
    rows = []
    for b in range(12, 16):
        choices = [
            r
            for r in range(110)
            if 1024 * b <= 12288 + 32 * r and 12288 + 32 * (r + 1) <= 1024 * (b + 1)
        ]
        assert choices
        rows.append(choices[0])
    print("E1 full rows", rows)
    halves = []
    for b in range(16, 30):
        choices = [
            (r, h)
            for r in range(109)
            for h in (0, 1)
            if 1024 * b <= 15808 + 128 * r + 64 * h
            and 15808 + 128 * r + 64 * h + 64 <= 1024 * (b + 1)
        ]
        assert choices
        halves.append(choices[0])
    print("T1 witness halves", halves)
    assert [
        sum(1 for i in range(128) if (i % 4 == 0) == flag) for flag in (True, False)
    ] == [32, 96]
    for t in range(4):
        for i in range(128):
            a = 128 * t + i
            assert [
                (a // 256 * 256 * 8 + a % 256 + 256 * j) // 128 for j in range(8)
            ] == [16 * (t // 2) + 2 * j + t % 2 for j in range(8)]
    assert 0 < sum(16**j for j in range(8)) < Q


def distribution():
    assert 1 < RHO < F(1000000024, 10**9)
    mass = {d: RHO / 16 if d else 1 - 15 * RHO / 16 for d in range(-8, 8)}
    assert min(mass.values()) > 0 and sum(mass.values()) == 1
    mean = sum(p * 224 * d * d for d, p in mass.items())
    assert mean == 4816 * RHO and mean < 4817
    print("tilted scalar mean in millionths", ceil(mean * 10**6))
    print("tilted scalar mass per digit, ceiling in 1e12", ceil(RHO * 10**12 / 16))


def fee():
    factor = flatness(WEIGHTS)
    assert sum(WEIGHTS) == 999998 and factor < F(1344, 10000)
    assert factor > 0
    assert 110 * 31 * 8 < Q // 2
    pieces = segments(128, 31, 2**98)
    assert sum(count for _, _, count in pieces) == 2**98
    assert all(1 <= k <= n <= 128 and count == comb(n, k) for n, k, count in pieces)
    paired = estimate(F(1344, 10000), 8)
    single = estimate(F(1344, 10000), 4)
    raw = 12 * (32 * single + 96 * paired)
    middle = 4 * 128 * 32 * F(12, Q**4)
    late = 14 * (F(1, 2**289) + 128 * 33 * F(2**32, Q) ** 1024 * F(1, 16**64))
    total = T * (raw + middle + late)
    assert total < F(204, 10**12)
    assert T * middle < F(1, 2**110) and T * late < F(1, 2**239)
    assert estimate(flatness((1,) * 16), 8) > F(1, 10**5)
    print(
        "weight sum and autocorrelation norm ceiling times 1e8",
        sum(WEIGHTS),
        ceil(factor * 10**8),
    )
    print(
        "colex pieces, pair and singleton cost times 1e20",
        len(pieces),
        ceil(paired * 10**20),
        ceil(single * 10**20),
    )
    print("selected union ceiling times 1e15", ceil(total * 10**15))
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    schedule()
    placement()
    distribution()
    fee()
