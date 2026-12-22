from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
from os import environ
import json
import sys

root = Path(environ["SRC"])
sys.path.insert(0, str(root / "slices"))
import hits

assert __debug__


def upper(x, y):
    return -(-x // y)


def check_support():
    layers = hits.SLICES[:15]
    paths = set()
    for n, k, forced in layers:
        mask = frozenset(forced)
        assert len(mask) + k == 31 and min(mask, default=128) > n
        for a, b in paths:
            assert any((i in b) != (i in mask) for i in range(max(a, n), 128))
        paths.add((n, mask))
    r = max(Q(k + 1, n - k) for n, k, _ in layers)
    assert r == Q(23, 59)
    missed = 2**98 - sum(comb(n, k) for n, k, _ in layers)
    assert 0 < missed == sum(comb(n, k) for n, k, _ in hits.SLICES[15:])
    fee = upper(12 * missed * 128 * hits.SCALE, 2**98)
    print("backward load", r, "discarded per row", missed, "fee", fee)
    return fee


def check_discount(p, rate, u, raw):
    assert 0 < p <= 20 and 23 * (4000 + 3 * p) * 5 <= 59 * 4000 * 2
    assert 1664**2 >= 2 * 110 * 256 * 48 and 27**48 > 2**60 * 10**48
    data = raw.copy()
    lines = Path(f"s{p}.dat").read_text().splitlines()
    assert len(lines) == 110 * 256 + 1
    for i, line in enumerate(lines):
        v, entry = map(int, line.split())
        assert i == v and 0 <= entry <= 2**60
        data[i] = entry
    while len(u) < 375:
        u.append(upper(rate * u[-1], 10**6))
    assert len(u) == 375 and min(u) >= 0
    c = [p * (5 * (2 * b - a) + 2 * w) for a, b, w in zip(u, u[1:], u[2:])]
    d = 5 * (1000 - p)
    slopes = [(y - x) * d for x, y in zip(u, u[1:])]
    assert min(c) >= 0
    assert all(x >= v for x, v in zip(slopes, c))
    assert all(y - x >= v + w for x, y, v, w in zip(slopes, slopes[1:], c, c[1:]))
    assert len(data) == 372 * 256 + 1
    grid = [
        ((256 - i) * u[k] + i * u[k + 1]) * 256 * d - i * (256 - i) * c[k]
        for k in range(373)
        for i in range(256)
    ]
    assert all(a <= b for a, b in zip(grid, grid[1:]))
    assert all(grid[v] >= x * 65536 * d for v, x in enumerate(data))
    tested = 0
    for a, b, z, future in zip(grid, grid[1:], grid[2:], grid[257:]):
        lhs = (a + z - 2 * b) * 5000 * 65536
        rhs = p * (5 * 256 * (z - a) + 5 * (z + a) + 4 * future)
        assert lhs >= rhs >= 0
        tested += 1
    assert tested == 372 * 256 - 1
    print("discount per thousand, knots and interior checks", p, len(u), tested)
    hits.one_row(u)
    return u


def balanced_rows():
    hits.balance()
    rows = []
    for m in range(hits.END + 1):
        counts = [1]
        for a in range(12):
            counts = hits.product(counts, hits.hyper((m + a) // 12))
        assert len(counts) == 373 and sum(counts) == hits.UNIFORM**12
        rows.append(counts)
    return rows


def prices(u, counts, fee):
    values = [sum(x * y for x, y in zip(v, u[:373], strict=True)) for v in counts]
    assert all(0 <= b - a <= c - b for a, b, c in zip(values, values[1:], values[2:]))
    den = hits.UNIFORM**12
    bill = [upper(values[0] * 128 * hits.SCALE, den * hits.UNIT)]
    for m in range(1, hits.END + 1):
        d = min(24, m)
        t = 1280 * d
        num = (
            (t - 18 * m) * values[m]
            + 18 * m * values[m - d]
            + 12 * hits.SLACK * den * t
        )
        bill.append(upper(num * 128 * hits.SCALE, den * hits.UNIT * t))
    return [
        upper((256 - i) * bill[k] + i * bill[k + 1], 256) + fee
        for e in range(0, 142501, 50)
        for k, i in [divmod(e, 256)]
    ]


def evaluate():
    rawfile = Path("baseline.txt").read_bytes()
    assert (
        sha256(rawfile).hexdigest()
        == (root / "columns/signs.sha256").read_text().split()[0]
    )
    raw = []
    for v, line in enumerate(rawfile.splitlines()):
        k, a, b = map(int, line.split())
        assert k == v
        raw.append(a + b)
    old, t, _ = json.loads(Path(environ["TARIFF"]).read_bytes())
    assert (
        sha256(json.dumps([old, t]).encode()).hexdigest()
        == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
    )
    fee = check_support()
    counts = balanced_rows()
    levels = [old]
    penalties = [0]
    for line in Path(__file__).with_name("knots.txt").read_text().splitlines():
        p, rate, *u = map(int, line.split())
        u = check_discount(p, rate, u, raw)
        levels.append(prices(u, counts, fee))
        penalties.append(p)
    values = [min(row) for row in zip(*levels, strict=True)]
    assert len(values) == 2851 and values == sorted(values)
    assert values[0] == 0 and values[-1] == hits.SCALE
    print("strict improvements", sum(x < y for x, y in zip(values, old)))
    for e in [
        20000,
        30000,
        35000,
        40000,
        42500,
        45000,
        47500,
        50000,
        51500,
        52500,
        55000,
        57500,
        60000,
        65000,
        70000,
        80000,
        90000,
        100000,
        120000,
        140000,
    ]:
        i = e // 50
        arg = min(range(len(levels)), key=lambda j: levels[j][i])
        print(e, old[i], values[i], penalties[arg])
    g = values[:2]
    for x in values[2:]:
        g.append(max(x, 2 * g[-1] - g[-2]))
    print("convex sample", g[900:1220:40], g[-1], g[-1] - g[-2])
    data = json.dumps(values).encode()
    print(sha256(data).hexdigest())
    Path("levels.json").write_bytes(data)


if __name__ == "__main__":
    evaluate()
