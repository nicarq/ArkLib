from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import comb, log2
from os import environ
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

assert __debug__

workers = 6


def count(exe):
    def part(i):
        data = check_output([exe, str(workers), str(i)])
        return [tuple(map(int, line.split())) for line in data.splitlines()]

    with ThreadPoolExecutor(workers) as pool:
        return list(pool.map(part, range(workers)))


with TemporaryDirectory() as directory:
    executable = Path(directory) / "bases"
    run(
        [
            environ.get("CXX", "c++"),
            "-std=c++17",
            "-O3",
            "-ftrapv",
            "-Wall",
            "-Wextra",
            "-Werror",
            Path(__file__).with_suffix(".cpp"),
            "-o",
            executable,
        ],
        check=True,
    )
    rows = count(executable)

cost = [0]
for r, expected in enumerate([247] * 4 + [97155, 10795, 255, 1, 0], 1):
    assert all(len(row) == 9 and row[r - 1][0] == r for row in rows)
    assert sum(row[r - 1][1] for row in rows) == expected
    total = sum(row[r - 1][2] for row in rows)
    if r <= 4:
        l = [6, 8, 10, 14][r - 1]
        d = (2**r - 1) * l - 2 ** (r - 1) * (6 * r - 1) - r * max(0, l - 11)
        total = Fraction(total, d)
    print(r, total)
    cost.append(total)
monomials = 128 * sum(comb(96, i) * comb(32, 31 - i) for i in range(11))
print("monomials", monomials)
for starts, bits in [(16, 16), (128, 13)]:
    bound = monomials + starts * (sum(cost[1:9]) - 255 * cost[9])
    print(starts, bound, log2(bound) - 98)
    assert bound * 2**bits < 2**98

assert bound * 10000 < 2**98
