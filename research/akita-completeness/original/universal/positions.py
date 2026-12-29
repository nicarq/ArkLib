import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb
from pathlib import Path

from highpair import records
from open8 import GROUP
from ordinary174 import FIXED, RESP
from rawface import eta
from rawsix import C as RAW
from tier174 import UNIT, fee
from vectorprice import amount, costs

assert __debug__


@cache
def steps(m, late):
    need = (m,) * 8 + ((4,) + (3,) * 5 if late else ())

    def choices(i):
        r, b = divmod(i, 10)
        if r in RESP:
            return (RESP.index(r), 8 + RESP.index(r))
        if 23 <= r <= 28 and b < 4 and late:
            return (-1, 16 + r - 23)
        return (-1,)

    def selected(i):
        return i if i < 8 else i - 8 if i >= 16 else -1

    remain = Counter(
        selected(c) for i in range(300) for c in choices(i) if selected(c) >= 0
    )
    dp = {(0,) * len(need): 1}
    out = []
    for z in range(64):
        g = tuple(range(z, 300, 64))
        options = [choices(i) for i in g]
        remain.subtract(selected(c) for cs in options for c in cs if selected(c) >= 0)
        opts = list(product(*options))
        nxt = Counter()
        changes = []
        for key, n in dp.items():
            for i, o in enumerate(opts):
                a = list(key)
                for c in o:
                    c = selected(c)
                    if c >= 0:
                        a[c] += 1
                if all(
                    v <= t <= v + remain[j]
                    for j, (v, t) in enumerate(zip(a, need, strict=True))
                ):
                    nxt[tuple(a)] += n
                    changes.append((key, tuple(a), i))
        dp = nxt
        out.append((g, opts, changes))
    assert dp == {need: comb(10, m) ** 8 * (4**5 if late else 1)}
    return need, out


def extrema(e, op, m=7, late=False, price=amount):
    need, st = steps(m, late)
    dp = {(0,) * len(need): (0, 0)}
    for z, (g, opts, changes) in enumerate(st):
        costs = [price(e, g, (z + 30) % 64, o, op) for o in opts]
        new = {}
        for k, l, i in changes:
            a, b = dp[k]
            a += costs[i]
            b += costs[i]
            if l in new:
                u, v = new[l]
                a = min(a, u)
                b = max(b, v)
            new[l] = (a, b)
        dp = new
    return tuple((fee + Q(x, UNIT)) / 512 for x in dp[need])


def score(e, op, primary, extra):
    assert not (primary & extra or primary & FIXED or extra & FIXED)
    total = 0
    for k in range(64):
        g = tuple(range(k, 300, 64))
        flag = tuple(0 if i in primary else 8 if i in extra else -1 for i in g)
        total += amount(e, g, (k + 30) % 64, flag, op)
    return (fee + Q(total, UNIT)) / 512


def charges():
    err, _ = costs()
    v = 160 * (Q(1, 2**170) + 256 * eta**64 * Q(1, 2**166))
    v += 320 * (1 + 256 * eta**32) * Q(1, 2**178)
    assert err + v * 2**136 < Q(5, 1000)
    common = Q(59, 2**149) + Q(2, 2**319) + Q(1, 2**148)
    common += Q(1, 2**172)
    assert eta ** (128 * 10) < Q(1001, 1000)
    cutoff = Q(3003 * 1200 + 1001 * 640, 1000 * 2**160)
    penalty = Q(3 * 3003, 1000 * 2**154)
    assert common + cutoff + penalty < Q(1, 2**143)
    print("primary", float(2**136 * (common + cutoff + penalty)))


def check():
    charges()
    response = {10 * r + b for r in RESP for b in range(10)}
    late = {10 * r + b for r in range(23, 29) for b in range(3 + int(r == 23))}
    assert len(response | FIXED) == 206 and len(response | FIXED | late) == 225
    assert max(len(set(range(i, 300, 64)) & (response | FIXED)) for i in range(64)) == 4
    e = [256 + ((i * 811) % 5210) for i in range(5904)]
    op = {i: GROUP for i in range(30)}
    for take in (False, True):
        removed = response | FIXED | (late if take else set())
        t = list(e)
        for i in removed:
            t[3312 + 8 * i : 3320 + 8 * i] = [0] * 8
        t[3072:3312] = [0] * 240
        for m in (8, 10):
            primary = {10 * r + b for r in RESP for b in range(m)}
            extra = removed - primary - FIXED
            a, b = extrema(e, op, m, take)
            v = score(e, op, primary, extra)
            assert a <= v <= b
            assert v == score(t, op, primary, extra)
            print("synthetic", len(removed), m, float(a), float(b))


def report(rows):
    data = [(e, op) for _, e, _, op in rows]
    for m in (7, 8, 9, 10):
        for late in (False, True):
            values = [extrema(e, op, m, late) for e, op in data]
            print(
                m,
                late,
                len(values),
                [
                    (float(max(v)), sum(z <= Q(39, 40) for z in v))
                    for v in zip(*values, strict=True)
                ],
                flush=True,
            )


if __name__ == "__main__":
    check()
    if len(sys.argv) > 1:
        report(
            records(
                *(Path(p).resolve() for p in sys.argv[1:4]),
                map(Path, sys.argv[4:]),
                raw=RAW,
            )
        )
