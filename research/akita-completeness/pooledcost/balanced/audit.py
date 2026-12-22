from collections import Counter
from fractions import Fraction as F
import os
from pathlib import Path
import json


Q = 4294967197
L = 16384
M = 2**160
S = 4096


def up(n, d):
    return (n + d - 1) // d


def geometric(n):
    def build(a, b, steps):
        y = [M]
        for _ in range(steps):
            y.append(up(y[-1] * a, b))
        return y

    small = [build(n + 1, n, S), build(n, n + 1, S)]
    big = [[M], [M]]

    def read(k):
        hi, lo = divmod(abs(k), S)
        t = int(k < 0)
        rows = big[t]
        while len(rows) <= hi:
            rows.append(up(rows[-1] * small[t][-1], M))
        return up(rows[hi] * small[t][lo], M)

    return read


def terms():
    one = Counter(x * x for x in range(-8, 8))
    two = Counter()
    for i, n in one.items():
        for j, m in one.items():
            two[i + j] += n * m
    four = Counter()
    for i, n in two.items():
        for j, m in two.items():
            four[56 * (i + j)] += n * m
    assert sum(four.values()) == 2**16
    return list(four.items())


def check():
    _, _, b = json.loads(Path(os.environ["TARIFF"]).read_bytes())
    c = json.loads(Path("levels.json").read_bytes())
    prices = json.loads(Path("quotes.json").read_bytes())
    intervals = Path(__file__).with_name("intervals.txt").read_text().splitlines()
    grid = terms()
    knots = []
    for i, t in enumerate(c):
        if i >= 2:
            t = max(t, 2 * knots[-1] - knots[-2])
        knots.append(t)
    while len(knots) < 4100:
        knots.append(2 * knots[-1] - knots[-2])

    def ticks(x):
        k, j = divmod(x + 49, 50)
        z = (50 - j) * knots[k] + j * knots[k + 1]
        assert z >= 50 * c[min(2850, up(x, 50))]
        return up(z * L, 50 * 10**9)

    pre = [ticks(x) for x in range(180001)]
    assert max(pre) < 1100 * L and pre == sorted(pre)
    tally = 0
    totals = 0
    for record, bands in zip(intervals, prices, strict=True):
        start, left, right, cutoff = record.split()
        l, r0, r1 = F(start), int(left), int(right)
        assert F(int(cutoff), 10**6) ** 4096 <= l
        for i, A in enumerate(bands):
            w = 5 - int(i == 1)
            baseline = (4 + w) * 4816 + 224 * int(i in [1, 2])
            if i < 2:
                n = up(100 * L, [r0, r1][i])
                power = geometric(n)
                assert 9 * (8 * 1100 * L + n) * l.denominator <= 16 * Q**2 * l.numerator
            for at, bill in enumerate(A):
                x = baseline + 50 * at
                if i >= 2:
                    assert bill * 10**9 >= L * c[min(2850, up(x, 50))]
                else:
                    t = sum(
                        mult * power(pre[x + shift] + 1 - bill) for shift, mult in grid
                    )
                    assert (
                        t**8 * 2**128 * l.denominator
                        <= (M * 65536) ** 8 * Q**4 * l.numerator
                    )
                    tally += 1
                totals += 1
    print("all integer energies covered", len(pre))
    print("independent directed product checks", tally, "of", totals, "charges")
    print("distinct grid energies", len(grid))
    assert len(b) == 512
    d = [(4 + (5 - int(i == 1))) * 4816 + 224 * int(i in [1, 2]) for i in b]
    for j in range(512):
        a = [k for k in range(j, 6144, 512) if 3312 <= k < 5712]
        assert d[j] == (4 + len(a)) * 4816 + 224 * int(80 <= j < 272)
        assert sorted(
            3 * (171 * (j - i) % 512 + p) + i for i in range(3) for p in [0, 512]
        ) == list(range(j, 3072, 512))
        assert sum(1 for k in range(j, 6144, 512) if 3072 <= k < 3312) == int(j < 240)
    print("all column counts, positions and response planes covered")


if __name__ == "__main__":
    if not __debug__:
        raise AssertionError
    check()
