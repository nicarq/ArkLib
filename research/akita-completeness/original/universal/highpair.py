import subprocess
import sys
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path

from open8 import GROUP
from rawface import CAPS, ROWS
from replayspectral import run
from sorttile import LATE
from tier174 import UNIT, amount, tilts, verify

assert __debug__

FEE = 154 * sum(Q(1, t) for t in tilts()[:13])


def check():
    verify()
    left = 2**98
    n, k = 128, 31
    counts = [0] * 32
    while left:
        j = max(i for i in range(k, n + 1) if comb(i, k) <= left)
        for d in range(k + 1):
            counts[d] += comb(j - d, k - d)
        left -= comb(j, k)
        n, k = j, k - 1
    assert counts[0] == 2**98
    p = Q(123, 500)
    v = Q(27, 100)
    assert all(c <= counts[0] * p**j for j, c in enumerate(counts))
    a, b, c = [(v / 2) ** n / factorial(n) - p / factorial(2 * n) for n in range(1, 4)]
    assert a > 0 and c > 0 and b * b < 4 * a * c and 7 * v > 1
    assert sum(Q(694, 1000) ** n / factorial(n) for n in range(6)) > 2
    for j in range(1, 8):
        d = (256 * j - 136) ** 2
        m = (256 * j + 120) ** 2 - d
        for x in range(-2184, 1912):
            assert m * (((x + 136) // 256) ** 2 - j * j) <= (2 * j + 1) * (x * x - d)
    assert Q(512, 2**160) + Q(1, 2**150) < Q(1, 2**148)
    assert 2 * 120 * (2048 * (2**14 + 1)) ** 2 + 2**28 < 2**63
    assert Q(994, 1000) + Q(3003, 1000 * 2**11) < 1
    assert Q(3581, 10**6) + Q(512, 2**24) < Q(4, 1000)
    print("fee", float(FEE / 512))


def score(e, h, op, actual=None, price=amount):
    e = e.copy()
    assert len(h) == 512 and all(0 <= x <= 28672 for x in h)
    e[2:1536:3] = h
    e[1538:3072:3] = [0] * 512
    total = 0
    rebate = {r: [] for r in range(24, 29)}
    if actual is not None:
        assert all(
            sum(i // 10 == r for i in actual) == 3 + (r == 23) for r in range(23, 29)
        )
        assert actual <= set(LATE.values())
    for z in range(64):
        g = list(range((z - 30) % 64, 300, 64))
        mask = [-1] * len(g)
        if z not in LATE or actual is not None and LATE[z] not in actual:
            total += price(e, g, z, mask, op)
            continue
        i = LATE[z]
        mask[g.index(i)] = 8
        hidden = price(e, g, z, mask, op)
        total += hidden
        if actual is None and i // 10 != 23:
            rebate[i // 10].append(price(e, g, z, [-1] * len(g), op) - hidden)
    if actual is None:
        total += sum(max(v) for v in rebate.values())
    return (FEE + Q(total, UNIT)) / 512


def records(roots, high, opexe, folders, raw=CAPS):
    paths = sorted(
        p.resolve()
        for d in folders
        for p in d.glob("*/L2_n0_input.i8")
        if (p.parent / "L3_n0_input.i8").is_file()
    )
    assert paths
    table = roots.read_text().split("#[")[1].split("]")[0]
    r = list(map(int, table.strip().strip(",").split(",")))
    assert len(r) == 256
    data = " ".join(str((x + 2**33) // 2**34) for x in r)
    heights = subprocess.check_output(
        [high, *paths], input=data, text=True
    ).splitlines()
    caps = subprocess.check_output([opexe, *paths], text=True).splitlines()
    for p, h, line in zip(paths, heights, caps, strict=True):
        s, path = line.split(" ", 1)
        assert str(p) == path and len(s) == 30 and set(s) <= set("012")
        e = run(p.parent)
        op = {r: raw for r in ROWS}
        op.update(
            {i: GROUP if f == "1" else [0] * 8 for i, f in enumerate(s) if f in "12"}
        )
        v = list(map(int, h.split()))
        assert all(e[2 + 3 * i] + e[1538 + 3 * i] <= b for i, b in enumerate(v))
        yield p, e, v, op


def replay(roots, high, opexe, folders):
    scores = []
    means = []
    for _, e, v, op in records(roots, high, opexe, folders):
        scores.append(score(e, v, op))
        means.append(sum(v) / 512)
        actual = {i for i in LATE.values() if i // 10 == 23 or i % 10 != 0}
        selected = score(e, v, op, actual)
        assert selected <= scores[-1]
        for i in actual:
            e[3312 + 8 * i : 3320 + 8 * i] = [0] * 8
        e[2:3072:3] = [0] * 1024
        assert selected == score(e, v, op, actual)
    print(
        "largest mean",
        max(means),
        "max",
        float(max(scores)),
        sum(x <= Q(39, 40) for x in scores),
        len(scores),
    )


if __name__ == "__main__":
    check()
    if len(sys.argv) > 1:
        replay(*(Path(p).resolve() for p in sys.argv[1:4]), map(Path, sys.argv[4:]))
