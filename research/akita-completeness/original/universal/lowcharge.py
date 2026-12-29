import subprocess
import sys
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

from dyadic import blocks, cell, cost, rep
from open8 import GROUP
from ordinary174 import FIXED, MAX_PLANE
from outputtest import unconditional
from rawface import ROWS
from rawsix import C as CAPS
from replayspectral import run
from sorttile import tile
from tier174 import UNIT, region, setup, tilts

assert __debug__
A = (60, 100, 80, 16)
B = (60, 130, 105, 22)
FEE = 154 * sum(Q(1, r) for r in tilts()[:13])
U = 2000
DEN = 10000 * U**4


def scaled(a):
    return [0, *[v * U ** (3 - j) for j, v in enumerate(a)]]


def penalty(a):
    _, u, v, w, d = scaled(a)

    def lower(x):
        value = x * (u + x * (v + x * (w + x * d)))
        shift = min(0, v + 3 * w * x + 6 * d * x * x)
        return UNIT * (4 * d * value - shift**2) // (2 * d * DEN)

    out = [10**30] * 575
    for x in range(28673):
        j = (x + 49) // 50
        out[j] = min(out[j], lower(x - 9632))
    return out


@cache
def adjusted(a, price):
    charges = penalty(a)

    @cache
    def new(n, y):
        return max(price(n, y + j) - p for j, p in enumerate(charges))

    return new


def zero_fee(a):
    x = Q(-4816, 1000)
    price = 2 * sum(v * x**j for j, v in enumerate(a, 1)) / 10000
    assert price > 0
    return price


def score(e, op, a):
    primary = FIXED if a == B else set()
    total = 0
    for z in range(64):
        g = set(range((z - 30) % 64, 300, 64))
        n = len(g & primary)
        base = [
            sum(e[k] for k in range(j, 3072, 512) if k % 3 != 0)
            + 224 * (80 <= j < 272)
            + MAX_PLANE * (j < 240 and z not in op)
            + sum(e[3312 + 8 * i + j % 8] for i in g - primary)
            for j in range(8 * z, 8 * z + 8)
        ]
        price = setup(region(z))[1] if a == B else unconditional
        total += tile(adjusted(a, price), n, base, [op[z]] if z in op else [])
    return (Q(total, UNIT) + (FEE if a == B else 0)) / 512


@cache
def grid(a, h, l, n):
    vals = cell(h, l)
    poly = [1]
    moments = [1]
    for j in range(1, 33):
        out = [0] * (len(poly) + 4)
        for i, u in enumerate(poly):
            for k, v in enumerate(scaled(a)):
                out[i + k] += u * v
        poly = out
        moments.append(sum(x * y for x, y in zip(poly, vals)))
    assert min(moments) >= 0
    return rep(tuple(moments), n)


def threshold(a, n, lo, hi, i):
    def moment(m):
        return sum(
            Q(grid(a, h, l, n)[i], 2 ** sum(cost(k, r) for k in m))
            for r, (h, l) in blocks.items()
        )

    bound = 2**296 * moment(lo) * moment(hi)
    x, y = 0, 50000
    while x + 1 < y:
        z = (x + y) // 2
        if bound <= (Q(z * n * DEN, 10000)) ** (2 * i):
            y = z
        else:
            x = z
    assert bound <= (Q(y * n * DEN, 10000)) ** (2 * i)
    return y


def tests():
    assert 4 * 9 * Q(101, 100) ** 2 / 2**12 + Q(1, 2**180) < Q(1, 80)
    assert 2 * Q(1, 2**10) < Q(4, 1000)
    c = (
        Q(59, 2**149)
        + Q(2, 2**319)
        + Q(3003, 1000) * (Q(1200, 2**160) + Q(1, 2**151) + Q(1, 2**154))
        + Q(1, 2**148)
    )
    assert c < Q(1, 2**143)

    for a in [A, B]:
        for lo, hi, i, j in [
            ((6, 4), (8, 6), 30, 32),
            ((4, 4), (4, 4), 28, 28),
            ((2, 2), (2, 2), 20, 20),
            ((12,), (12,), 20, 22),
        ]:
            b, c = threshold(a, 128, lo, hi, i), threshold(a, 64, lo, hi, j)
            print(a, lo, hi, b, c, float(Q(7 * b + c, 40000)), flush=True)


def witness(i, mode):
    mask = 2**64 - 1
    x = (1 + (i + 1) * 0x9E3779B97F4A7C15) & mask
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & mask
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & mask
    x ^= x >> 31
    if mode == "random":
        return x % 4294967197
    assert mode == "dig64"
    return -sum(64 << (7 * j) for j in range(5) if (x >> j) & 1) % 4294967197


@cache
def all_active(mode):
    return all(
        any(witness(2**20 * b + j, mode) for j in range(32)) for b in range(1024)
    )


def diagnostic(path):
    s = (path.parent / "stdout").read_text().split()
    assert "seed=1" in s and "nv=30" in s
    mode = next(t.split("=")[1] for t in s if t.startswith("input="))
    b = path.read_bytes()
    if mode == "zero":
        assert not any(b)
        return False
    assert all_active(mode)
    for t in range(60):
        i = 128 * (15808 + 128 * t)
        assert any(b[i : i + 128**2])
    for r in range(8):
        assert len(range(r, 60, 8)) >= 7
        assert (
            sum(
                t % 8 == r
                and any(
                    256 * t <= 16768 + 11 * j and 16768 + 11 * (j + 1) <= 256 * (t + 1)
                    for j in range(1024)
                )
                for t in range(65, 109)
            )
            >= 5
        )
    return True


def replay(exe, folders):
    paths = sorted(
        p.resolve()
        for d in folders
        for p in d.glob("*/L2_n0_input.i8")
        if (p.parent / "L3_n0_input.i8").is_file()
    )
    assert paths
    data = subprocess.check_output([exe, *paths], text=True).splitlines()
    vals = []
    dense = []
    for p, line in zip(paths, data, strict=True):
        s, path = line.split(" ", 1)
        assert str(p) == path and len(s) == 30 and set(s) <= set("012")
        e = run(p.parent)
        dense.append(diagnostic(p))
        op = {r: CAPS for r in ROWS}
        op.update(
            {i: GROUP if f == "1" else [0] * 8 for i, f in enumerate(s) if f in "12"}
        )
        vals.append([score(e, op, a) for a in (A, B)])
        e[0:3072:3] = [MAX_PLANE] * 1024
        assert vals[-1] == [score(e, op, a) for a in (A, B)]
    print("nonzero", sum(dense), "of", len(dense))
    for col, fees, a in zip(
        zip(*vals, strict=True), [(971, 1425), (1264, 1889)], (A, B), strict=True
    ):
        price = Q(7 * fees[0] + fees[1], 40000)
        out = [
            v + (price if d else zero_fee(a)) for v, d in zip(col, dense, strict=True)
        ]
        assert max(out) < Q(39, 40)
        print("max base", float(max(col)), "max total", float(max(out)), len(col))


if __name__ == "__main__":
    if len(sys.argv) > 1:
        replay(Path(sys.argv[1]).resolve(), map(Path, sys.argv[2:]))
    else:
        tests()
