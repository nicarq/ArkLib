import json
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

import anglescan
import capped_menu
from classes import profile
from endpoints import FEES, D, extras, low
from guide import combine, envelope, quotes
from levels import NEG, RANGE, fee, high
from verify_prices import check_components

anglescan.CHANNELS = (*anglescan.CHANNELS, 25000, 30000, 40000, 50000)
assert __debug__


def guides():
    g, p = quotes()
    curves = []
    for y in g:
        x = y[:2]
        for a in y[2:]:
            x.append(max(a, 2 * x[-1] - x[-2]))
        assert all(0 <= a <= b for a, b in zip(y, x))
        assert all(0 <= b - a <= c - b for a, b, c in zip(x, x[1:], x[2:]))
        assert x[-1] - x[-2] <= 14246000 * 50
        curves.append(x)
    return curves, p


def header(f, profiles, times):
    g, p = guides()
    for row in g + p:
        print(*row, file=f)
    print(len(profiles), len(times), *times, file=f)
    for atoms, data in profiles:
        print(len(atoms), len(data), file=f)
        print(*(q for a in atoms for q in a), file=f)
        for t, gap in data:
            a = t % 100
            b = t // 100 % 100
            print(a, b, gap, *profile(t)[a : b + 1], file=f)


def lowlist():
    yield -1, low(-3)
    for n, (i, t, lines) in enumerate(json.loads(Path("low-fine.json").read_text())):
        assert i == n and t == n + 1
        yield n, envelope([(224 * z, y) for z, y in lines])


def offers(tag):
    if tag == "endpoint":
        table = list(lowlist())
        assert len(table) == 130
        for h in RANGE:
            for t, y in [(0, low(-3)), *extras()]:
                for n, q in table:
                    yield (
                        n,
                        t,
                        h,
                        int(t == D),
                        combine(high(h), q, *([y] if t < D else [])),
                    )
    elif tag == "angles":
        for n, q in lowlist():
            if n >= 0:
                for h in NEG:
                    yield n, 0, h, 1, combine(high(h), q)
        for n, d, knots in json.loads(Path("low-sectors.json").read_text()):
            q = envelope([(224 * z, y) for z, y in knots])
            for h in (*RANGE, *NEG):
                yield n, d, h, 1, combine(high(h), q)
    else:
        raise ValueError(tag)


def emit(tag, profiles, k):
    times = FEES if tag == "endpoint" else anglescan.CHANNELS
    with open("score.in", "w") as f:
        header(f, profiles, times)
        for n, t, h, flag, z in offers(tag):
            print(n, t, h, flag, len(z), file=f)
            print(*(q for x in z for q in x), file=f)
    with open("score.in") as f, open(tag + ".out", "w") as g:
        subprocess.run(["./score", str(k)], stdin=f, stdout=g, check=True)
    Path("score.in").unlink()


def angular(k):
    v = defaultdict(dict)
    for line in Path("endpoint.out").read_text().splitlines():
        n, t, u, s, m, *row = map(int, line.split())
        assert s == k
        if n >= 0 and t == D and m in anglescan.CHANNELS:
            for j, y in enumerate(row):
                v[u, j, m, n][0] = y + fee(u)
    for line in Path("angles.out").read_text().splitlines():
        n, d, u, s, m, *row = map(int, line.split())
        assert s == k
        for j, y in enumerate(row):
            if d == 0:
                assert u in NEG
                v[u, j, m, n][0] = y + fee(u)
            else:
                v[u, j, m, n][d] = min(y + fee(u), v[u, j, m, n][0])
    return v


def solve(k):
    capped_menu.SLOPES = (k,)
    assert all(capped_menu.fee(h) == fee(h) for h in RANGE)
    for high_end in RANGE[1:]:
        capped_menu.HIGH = high_end
        capped_menu.fit(capped_menu.reduce_table(), high_end)


if __name__ == "__main__":
    sl = int(sys.argv[1])
    assert 48 <= sl <= 128
    check_components()
    profiles = json.loads(Path("class-table.json").read_text())
    for tag in ["endpoint", "angles"]:
        print("sweep", tag, flush=True)
        emit(tag, profiles, sl)
    solve(sl)
