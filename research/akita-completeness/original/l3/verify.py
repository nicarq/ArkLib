from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, floor

from bridge import ARCHIVE, SRC, J, N, Q, U, line, old

SUR = (1539, 1303, 1250, 1232)
TEST = (
    (4880, 140, 360, 250000000, 750),
    (4880, 130, 350, 55000000, 750),
    (4680, 130, 340, 11500000, 750),
    (4680, 100, 260, 2250000, 750),
    (4620, 70, 200, 960000, 750),
    (4540, 50, 120, 720000, 750),
    (4420, 30, 90, 460000, 750),
    (3440, 180, 400, 1200000, 950),
    (4560, 50, 160, 1200000, 950),
    (4700, 10, 10, 1200000, 950),
)
TRANSFER = F(1000421, 995000)
FIXED = F(205, 10**12)
EXTRA = F(2306, 10**9)
SCALE = 10**7
MU = F(377591, SCALE) ** 4
NU = F(319372, SCALE) ** 4
assert FIXED + F(2305, 10**9) <= EXTRA
assert F(204, 10**12) + F(251, 250) * 218 * F(1, 2**289) < FIXED
assert F(1000421, 10**6) * (
    7 * F(1, 2**19450) + 512 * 77 * 257 * F(1, 2**42) * F(Q, Q - 128 * 99)
) <= F(2305, 10**9)
if not __debug__:
    raise RuntimeError("Enable assertions")


@cache
def loss(p):
    def check(j):
        s = F(1)
        for i in range(64, 0, -1):
            s = 1 + s * F(j, U * i)
        return p * s >= 1

    a, b = -1, 20 * U
    while b - a > 1:
        j = (a + b) // 2
        if check(j):
            b = j
        else:
            a = j
    assert check(b)
    return F(b, U)


def margin(v, k, a, b, delta, center, slope):
    assert 1 >= b > a >= delta >= F(1, 2**39)
    return floor(
        min(v - k * loss(p) - U * (center + slope * (p - delta)) for p in (a, b))
    )


def archive():
    data = old()
    logs = [
        tuple(map(int, x.split()[-3:]))
        for x in (SRC / "pooledcost/switching/switch_prices.log")
        .read_text()
        .splitlines()
        if x.startswith("lower level ")
    ]
    assert len(logs) == 8
    for j, row in enumerate(ARCHIVE):
        _, k, y = line(row, 1, SUR, True)
        slack = [x - z for x, z in zip(y, data[j])]
        assert min(slack) >= 0
        v = U * row[0] + sum(a * b for a, b in zip(data[j], N)) // 512
        assert logs[j] == (j, v, k)
        print("switch", j, v, k, "slack", *slack, flush=True)
    return logs


def score(logs, rows, breaks, pay, score, e):
    starts = [F(x, U) for x in breaks]
    a = starts[0]
    assert starts[-1] == 1 and e + TRANSFER * (a + pay) < F(4, 1000)
    margins = []
    for j, (x, y) in enumerate(pairwise(starts)):
        f, c = rows[j][-2:]
        assert c == 750
        _, v, k = logs[j]
        margins.append(margin(v, k, x, y, a, score, f * MU / pay))
    assert min(margins) >= 0, margins
    print(
        "score",
        score,
        "margins",
        *margins,
        "exhaustion in trillionths",
        ceil(10**12 * (e + TRANSFER * (a + pay))),
    )


def direct():
    logs = []
    for j, row in enumerate(TEST):
        v, k, y = line(row)
        print("direct", j, v, k, "margins", *y, flush=True)
        logs.append((j, v, k))
    return logs


def tails(logs):
    free = F(1, SCALE)
    cap = 4200
    budget = (F(4, 1000) - FIXED) / TRANSFER
    h = 1200000 * NU
    steps = [free, F(1, 10), F(99, 100), F(1)]
    for b in [1850, 1920, 2050, 2250]:
        out = []
        d = cap - b
        for i, (x, y) in enumerate(pairwise(steps), 7):
            assert TEST[i][-2:] == (1200000, 950)
            _, v, k = logs[i]
            out.append(margin(v, k, x, y, free, b, d))
        assert min(out) >= 0
        print(
            "linear",
            b,
            d,
            "margins",
            *out,
            "allowance in billionths",
            floor(J * (d * (budget - free) - h)),
        )
    b = 1850
    D = (cap - b) ** 2
    rs = [5000, 1175, 1175]
    out = []
    for i, (x, y) in enumerate(pairwise(steps), 7):
        _, v, k = logs[i]
        r = rs[i - 7]
        out.append(margin(v, k, x, y, free, b + F(D, 4 * r), r))
    assert min(out) >= 0
    print(
        "square",
        b,
        D,
        "margins",
        *out,
        "allowance in millionths",
        floor(U * D * (budget - free - h / min(rs))),
    )


if __name__ == "__main__":
    oldlogs = archive()
    score(
        oldlogs,
        ARCHIVE,
        [360, 1950, 33500, 300000, 640000, 965000, 1000000],
        F(3590, U),
        4800,
        EXTRA,
    )
    plain = direct()
    score(
        plain,
        TEST,
        [470, 1550, 8000, 36000, 300000, 640000, 950000, 1000000],
        F(3480, U),
        3800,
        FIXED,
    )
    score(
        plain,
        TEST,
        [360, 1550, 8000, 36000, 300000, 640000, 950000, 1000000],
        F(3590, U),
        3790,
        EXTRA,
    )
    score(
        oldlogs,
        ARCHIVE,
        [389, 1950, 33500, 300000, 640000, 965000, 1000000],
        F(3586, U),
        4800,
        EXTRA,
    )
    score(
        plain,
        TEST,
        [389, 1550, 8000, 36000, 300000, 640000, 950000, 1000000],
        F(3586, U),
        3800,
        EXTRA,
    )
    tails(plain)
