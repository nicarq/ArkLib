import sys
from fractions import Fraction as F
from functools import cache
from math import prod
from pathlib import Path

q = 2**32 - 99
R = F(1001, 1000)
S = F(101, 100)
assert F(2**32, q) ** (3 * 128) * F(1000000002, 1000000000) < R


def sources(j):
    return [r for r in range(30) for b in range(10) if (30 + 10 * r + b) % 64 == j // 8]


def nominal(j):
    return 4 if 80 <= j < 240 else 5


def covered(j):
    return sum(r >= 15 for r in sources(j))


for j in range(512):
    for d in range(3):
        assert [k for k in range(1024) if (3 * k + d) % 512 == j] == [
            (171 * (j - d)) % 512 + a for a in (0, 512)
        ]
    assert len(sources(j)) == nominal(j)
    assert covered(j) in (2, 3)
    assert any(r < 12 for r in sources(j))
floors = [[142, 116, 94], [117, 94, 77], [96, 77, 61]]
price = sum(
    F(1, 2 ** (x + y + floors[i][j]))
    for i, x in enumerate((0, 26, 57))
    for j, y in enumerate((0, 33, 61))
)
eps = sum(F(1, 2**i) for i in (155, 163, 151, 257, 500))


def total(multiplier):
    return (
        R * (F(1, 2**148) + F(512, 2**160))
        + F(39, 40) ** 4096
        + S**3 * (R * price * multiplier + F(64, 2**151) + eps)
    )


for extra in range(13):
    assert total(2**extra) < F(1, 2 ** (141 - extra))
print(
    "One measured residual test. Residual ratios 2^(8k) give joint L3 costs below 2^(-141+k), k=0..12."
)


def check(file, l3, scatter, bands):
    import csv

    sys.path.insert(0, str(l3))
    import propagate as p

    rows = []
    with open(file) as f:
        for j, row in enumerate(csv.DictReader(f)):
            assert 0 <= j < 512 and int(row["column"]) == j
            low, middle, early, opening, high = [
                int(row[key]) for key in ("low", "middle", "early", "opening", "high")
            ]
            n, m = nominal(j), covered(j)
            if bands:
                m = sum(
                    r >= 15 or b >= 4
                    for r in range(30)
                    for b in range(10)
                    if (30 + 10 * r + b) % 64 == j // 8
                )
            assert (
                0 <= low <= 28672
                and 0 <= middle <= 28672
                and 0 <= early <= (n - m) * 14336
            )
            assert 0 <= opening <= 14336 * (j < 240) and 0 <= high <= 28672
            bit = 224 * (80 <= j < 272)
            rows.append(
                (
                    n,
                    m,
                    low,
                    middle,
                    high,
                    early + opening + bit,
                    (5800 if j < 240 else 700) + bit,
                )
            )
    assert len(rows) == 512
    rows = [
        (
            n,
            m,
            rows[(171 * j) % 512][2]
            + rows[(171 * (j - 1)) % 512][3]
            + rows[(171 * (j - 2)) % 512][4]
            + u,
            (
                rows[(171 * j) % 512][2] + rows[(171 * (j - 1)) % 512][3]
                if scatter
                else low + middle
            )
            + v,
        )
        for j, (n, m, low, middle, high, u, v) in enumerate(rows)
    ]

    @cache
    def weights(a):
        return [p.exp2up(F(x, p.UNIT) * a) for x in p.TABLE]

    @cache
    def kernel(a, n, u):
        values = weights(a)
        base = p.up(u, 50)
        return p.up(
            sum(
                v * values[min(base + j, len(values) - 1)]
                for j, v in enumerate(p.counts(n))
            ),
            2 ** (512 * n),
        )

    best = 0
    for i in (
        (6, 8, 10, 11, 12, 13, 14, 15) if scatter else (6, 8, 9, 10, 11, 12, 13, 14)
    ):
        a = F(i, 4)
        left = prod(kernel(a, m, u) for n, m, u, v in rows)
        right = prod(kernel(a, n, v) for n, m, u, v in rows)
        k = next((k for k in range(13) if left <= right << (8 * k)), 13)
        print(a, k if k <= 12 else "uncovered")
        best = max(best, k)
    print("uncovered" if best > 12 else "covered at k=" + str(best))


bands = "--bands" in sys.argv
if bands:
    sys.argv.remove("--bands")
scatter = "--scatter" in sys.argv
if scatter:
    sys.argv.remove("--scatter")
if len(sys.argv) > 1:
    check(
        Path(sys.argv[1]),
        Path(sys.argv[2])
        if len(sys.argv) > 2
        else Path(__file__).resolve().parent.parent / "l3",
        scatter or bands,
        bands,
    )
