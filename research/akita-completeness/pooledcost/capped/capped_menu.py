import json
import subprocess
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import ceil
from pathlib import Path

from endpoints import FEES, RANGE, SLOPES, fee
from guide import up
from ratebook import table_mu
from tensor import D

X = [[int(64 - n) ** r * 64 ** (12 - r) for r in range(1, 13)] for n in range(129)]
DEN = 64**12


def reduce_table():
    vals = defaultdict(dict)
    for line in Path("endpoint.out").read_text().splitlines():
        n, t, u, s, m, *row = map(int, line.split())
        if u in [0, HIGH]:
            for j, y in enumerate(row):
                vals[s, j, t, m, u][n] = y + fee(u)
    assert len(vals) == len(SLOPES) * 4 * (D + len(FEES)) * 2
    return vals


def rates(v0, v1, ready, kind):
    def r(n):
        return max(0, up(v1[n] - v0[n], HIGH))

    if ready:
        return [r(-1)]
    p = r(64)
    if kind == "tensor":
        return sorted({r(0), p, r(48)})
    return sorted(
        set(
            [r(i) for i in [0, 32, 40, 48, 56, 60, 64, 68, 72]]
            + [p * 11 // 10, p * 12 // 10, p * 15 // 10]
        )
    )


def choices(db, s, j, ready):
    ns = [-1] if ready else range(129)
    for label, menu in [("branch", FEES), ("hard", [0])]:
        t = D if label == "branch" else 0
        for m in menu:
            u, v = db[s, j, t, m, 0], db[s, j, t, m, HIGH]
            for b in rates(u, v, ready, label):
                yield label, m, b, [max(u[n], v[n] - b * HIGH) for n in ns]
    gap = max(db[s, j, D, 0, 0][n] - db[s, j, 1, 0, 0][n] for n in ns) // D
    for p in [
        0,
        gap // 4,
        gap // 2,
        3 * gap // 4,
        gap,
        3 * gap // 2,
        2 * gap,
        3 * gap,
        5 * gap,
        8 * gap,
        13 * gap,
        21 * gap,
    ]:
        u, v = (
            {
                n: max(db[s, j, t, 0, h][n] - (t - 1) * p for t in range(1, D + 1))
                for n in ns
            }
            for h in [0, HIGH]
        )
        for b in rates(u, v, ready, "tensor"):
            yield "tensor", p, b, [max(u[n], v[n] - b * HIGH) for n in ns]


def fit(db, high):
    keys = []
    mu = table_mu()
    plans = []
    with open("candidates.in", "w") as f:
        for k in range(3):
            for v in X:
                print(
                    1,
                    *[float(q - Q(x, DEN)) for q, x in zip(mu[k][1:], v, strict=True)],
                    file=f,
                )
        for s, j, ready in product(SLOPES, range(4), [0, 1]):
            for label, p, b, vals in choices(db, s, j, ready):
                if ready:
                    plans.append([s, j, ready, 0, label, p, b, vals[0]])
                    continue
                for k in range(3):
                    keys.append(((s, j, ready, k, label, p, b), vals))
                    cap = max(vals)
                    print(k, *[cap - x for x in vals], file=f)
    with open("candidates.in") as f, open("candidates.out", "w") as w:
        subprocess.run(["./candidate"], stdin=f, stdout=w, check=True)
    Path("candidates.in").unlink()
    for ((s, j, ready, k, label, p, b), vals), line in zip(
        keys, Path("candidates.out").read_text().splitlines(), strict=True
    ):
        cs = list(map(int, line.split()))
        assert len(cs) == 12 and min(cs) >= 0 and b >= 0 and p >= 0
        nz = [(i, z) for i, z in enumerate(cs) if z]
        c = up(
            max(
                v * DEN - sum(z * x[i] for i, z in nz)
                for x, v in zip(X, vals, strict=True)
            ),
            DEN,
        )
        raw = ceil(c + sum(z * mu[k][1 + i] for i, z in nz))
        plans.append([s, j, ready, k, label, p, b, raw])
    print(len(keys), len(plans), flush=True)
    Path("plans" + str(high) + ".json").write_text(json.dumps(plans))


if __name__ == "__main__":
    for HIGH in RANGE[1:]:
        fit(reduce_table(), HIGH)
