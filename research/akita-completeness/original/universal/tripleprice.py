import json
import sys
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from subprocess import run

from coverprice import (
    BUDGET,
    COVER,
    FEES,
    MAX_PLANE,
    OPTIONS,
    UNIT,
    amount,
    chain,
    chosen,
    eta,
    parts,
    penalty,
    q,
    response,
    table,
    verify,
)
from coverprice import cover as opening

assert __debug__
RATE = 16
EARLY = tuple(range(120, 140)) + tuple(range(160, 230))
DELETED = frozenset(i for i in EARLY if i // 10 != 16 and (i + 30) % 64 >= 10)
SPLIT = 32


@cache
def price(w, count, y, clip):
    value = response(0, w, y, clip)
    for n in range(1, count + 1):
        good, bad = penalty(n, RATE)
        value = max(
            value,
            max(response(1, w, y + i, clip) - p for i, p in enumerate(good)),
            max(
                response(0 if n == 1 else 2, w, y + i, clip) - p
                for i, p in enumerate(bad)
            ),
        )
    return value


@cache
def menu(w, count, new, clip):
    budget, options = opening() if new else (BUDGET, OPTIONS)

    def cost(y):
        return price(w, count, y, clip)

    @cache
    def curve(y):
        return chain((b, cost(y + i)) for b, i in options)

    @cache
    def val(y, num, den):
        if num < 0:
            return cost(y)
        u, h = curve(y)
        return u * den + sum(max(0, x * den - num * t) for x, t in h)

    def dual(ys):
        _, slopes = parts(curve(y) for y in ys)
        b = budget
        for gain, t in slopes:
            if b <= t:
                return gain, t
            b -= t
        return 0, 1

    return cost, val, dual


def qualifies(z, counts):
    if z < 30:
        return False
    return all(
        counts[((171 * j % 512 + off - 448) % 1024) // 128] >= 10
        for j in range(8 * z, 8 * z + 8)
        for off in (0, 512)
    )


def score(e, op, hs, counts, both):
    fee = Q(150 * UNIT * (2 if both else 7), RATE) + 6 * FEES[0]
    total = fee
    for z in range(64):
        retained = [i for i in range((z - 30) % 64, 300, 64) if i not in DELETED]
        b = [
            224 * (80 <= j < 272)
            + MAX_PLANE * (z < 30 and z not in op)
            + sum(e[3312 + 8 * i + j % 8] for i in retained)
            for j in range(8 * z, 8 * z + 8)
        ]
        caps = [(x + 49 * i.bit_count()) // 50 for i, x in enumerate(hs[z])]
        new = op.get(z) == COVER
        if z < 10:
            cov = any(e[3312 + 8 * chosen(z) + j] for j in range(8))
            tab = table(-1, cov, new)
        else:
            tab = menu(
                60 if z < 30 else 25, 1 + int(22 <= z < 42), new, qualifies(z, counts)
            )
        total += amount(b, op.get(z), caps, tab)
    return total / (512 * UNIT)


def check():
    verify()
    assert len(DELETED) == 74
    assert all(
        sum((i + 30) % 64 == z for i in DELETED) == (z >= 10) + (22 <= z < 42)
        for z in range(64)
    )
    assert [chosen(z) for z in range(10)] == list(range(162, 172))
    for lo, hi, op, raw, a, b in [
        (10, SPLIT, 12, 17, 12, 36),
        (SPLIT, 64, 13, 20, 36, 60),
    ]:
        group = [i for i in DELETED if lo <= (i + 30) % 64 < hi]
        assert {i // 10 for i in group if i % 10 < 4} == {op, raw, raw + 1, raw + 2}
        assert all(i // 10 in (12, 13, 17, 18, 19, 20, 21, 22) for i in group)
        assert len(group) <= 42
        assert (raw * 1024 - 15808) // 128 == a and (
            (raw + 3) * 1024 - 15809
        ) // 128 == b
        for r in range(raw, raw + 3):
            assert (
                sum(0 <= (r * 1024 + j - 15808) // 128 < 60 for j in range(1024)) >= 960
            )
    assert 60 * 256 == 6 * 2560 and 960 * 16 == 15360
    spaces = 3 * 16384 + 128
    pairs = 16 * 1024
    bad = 16 * q ** (64 * 3) * 33 ** (2 * pairs) * 16 ** (2 * (spaces - pairs))
    assert bad * 2**50000 < q**15360
    assert eta ** (42 * 128) < Q(1001, 1000)
    extra = (
        Q(1, 2**50000)
        + Q(1, 2**18000)
        + Q(1001, 1000)
        * (Q(432, 2**160) + Q(9, 2**150) + Q(7, 2**151) + Q(544 - 160, 2**154))
    )
    assert extra * 2**136 + Q(8927, 10**6) < Q(11183, 10**6)
    for w in [25, 60]:
        for n in [1, 2]:
            c = menu(w, n, True, w == 25)
            for y in [200, 300, 400, 530]:
                for a, b in [(0, 1), c[2]([y] * 8)]:
                    assert c[1](y, a, b) == max(
                        c[0](y + i) * b - j * a for j, i in opening()[1]
                    )
    print("omitted", len(DELETED), "extra", float(extra * 2**136), flush=True)


def flags(data, exe, root):
    paths = [x[0] for x in data]
    if root:
        paths = [str(Path(p).with_name("L0_n0_z.i32")) for p in paths]
    text = run(
        [str(Path(exe).resolve())],
        input="".join(p + "\n" for p in paths),
        text=True,
        check=True,
        capture_output=True,
    ).stdout
    out = []
    for p, row in zip(paths, text.splitlines(), strict=True):
        values = row.split(" ", 2 if root else 1)
        assert values[-1] == p and values[0] in ("0", "1")
        out.append(values[0] == "1")
    return out


def replay(data, opening_flags, high, low):
    prices = []
    count = 0
    for (path, e, op, _, hs), s, m, n in zip(
        data, opening_flags, high, low, strict=True
    ):
        x = Path(path).read_bytes()
        nn = [
            any(x[128 * (15808 + 128 * u) : 128 * (15808 + 128 * u + 128)])
            for u in range(109)
        ]
        counts = [sum(nn[a::8]) for a in range(8)]
        op = {int(k): v for k, v in op.items()}
        assert len(s) == 30 and set(s) <= set("012")
        for z, i in enumerate(s):
            if i == "1":
                op[z] = COVER
            if i == "2":
                op[z] = [0] * 8
        v = score(e, op, hs, counts, m and n)
        count += int(m and n)
        if not prices:
            erase = e.copy()
            erase[:3312] = [14336] * 3312
            for i in DELETED:
                erase[3312 + 8 * i : 3320 + 8 * i] = [14336] * 8
            assert v == score(erase, op, hs, counts, m and n)
            assert score(e, op, hs, counts, False) - score(
                e, op, hs, counts, True
            ) == Q(5 * 150, RATE * 512)
        prices.append(v)
    print(
        "records",
        len(prices),
        "both",
        count,
        "maximum",
        max(prices),
        float(max(prices)),
        flush=True,
    )
    assert max(prices) <= Q(370, 1000)


if __name__ == "__main__":
    check()
    if len(sys.argv) > 1:
        filename, flagfile, high, low = sys.argv[1:]
        data = [json.loads(x) for x in Path(filename).read_text().splitlines()]
        replay(
            data,
            Path(flagfile).read_text().splitlines(),
            flags(data, high, False),
            flags(data, low, True),
        )
