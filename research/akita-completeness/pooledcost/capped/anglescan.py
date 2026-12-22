import json
import subprocess
from collections import defaultdict
from itertools import product
from math import ceil, comb
from pathlib import Path

from capped_menu import DEN, X
from chunks import BAD, DENSITY, count, layers
from endpoints import RANGE, SLOPES, D, fee, high, middle
from guide import Q, combine, envelope, quotes, up
from ratebook import table_mu

QUARTER = Q(167051, 10**6)
CHANNELS = (0, 1200, 2500, 5000, 7500, 10000, 15000, 20000)


def prior():
    def val(s):
        h = 0
        for n, k in layers():
            x = count(n, s, 16)
            terms = sum(
                comb(x, j) * comb(n - x, k - j) * 2 ** (x - j)
                for j in range(min(x, k) + 1)
            )
            h += Q(terms, 2**x)
        return DENSITY * h / 2**98 + BAD

    top = max(val(s) for s in range(128))
    print("quarter moment", float(top), QUARTER, flush=True)
    assert top <= QUARTER


def sweep():
    g, p = quotes()
    with open("angles.in", "w") as f:
        for r in list(g) + p:
            print(*r, file=f)
        print(len(CHANNELS), *CHANNELS, file=f)
        print(len(SLOPES), *SLOPES, file=f)
        for n, d, knots in json.loads(Path("sectors.json").read_text()):
            q = envelope([(224 * z, y) for z, y in knots])
            for h in RANGE:
                atoms = combine(middle(), high(h), q)
                print(
                    n, d, h, 1, len(atoms), *[v for pair in atoms for v in pair], file=f
                )
    with open("angles.in") as f, open("angles.out", "w") as g:
        subprocess.run(["./endpoint"], stdin=f, stdout=g, check=True)
    Path("angles.in").unlink()


def data():
    v = defaultdict(dict)
    for line in Path("endpoint.out").read_text().splitlines():
        n, t, u, s, m, *row = map(int, line.split())
        if n >= 0 and t == D and m in CHANNELS:
            for j, y in enumerate(row):
                v[u, j, m, n][0] = y + fee(u)
    for line in Path("angles.out").read_text().splitlines():
        n, d, u, s, m, *row = map(int, line.split())
        assert s == 78
        for j, y in enumerate(row):
            v[u, j, m, n][d] = min(y + fee(u), v[u, j, m, n][0])
    return v


def fees(db, h, j, m):
    def energy(d):
        return max(0, up(db[h, j, m, 64][d] - db[0, j, m, 64][d], h))

    step = energy(0)
    choices = sorted(
        {
            step,
            energy(16),
            energy(40),
            step + 100,
            step + 200,
            step + 350,
            step + 700,
        }
    )
    for b in choices:
        mesh = []
        for n in range(129):
            row = []
            active = 24 <= n <= 104
            for d in range(0, 129 - n, 8) if active else [0]:
                maxd = min(d + 7, 128 - n) if active else 128 - n
                a = max(db[0, j, m, n][d], db[h, j, m, n][d] - b * h)
                row.append((a, 128 - n - 2 * maxd))
            mesh.append(row)
        for r in [
            200000,
            400000,
            600000,
            800000,
            1000000,
            1250000,
            1500000,
            1750000,
            2000000,
            2500000,
            3000000,
            3500000,
            4000000,
        ]:
            yield b, r, [max(a - r * t for a, t in row) for row in mesh]


def solve():
    db = data()
    mu = table_mu()[0]
    series = []
    for h in RANGE[1:]:
        with open("rates.in", "w") as f:
            for _ in range(3):
                for x in X:
                    print(
                        1,
                        *[float(a - Q(b, DEN)) for a, b in zip(mu[1:], x, strict=True)],
                        file=f,
                    )
            series = []
            for j, m in product(range(4), CHANNELS):
                for b, r, costs in fees(db, h, j, m):
                    top = max(costs)
                    print(0, *[top - v for v in costs], file=f)
                    series.append((j, m, b, r, costs))
        with open("rates.in") as f, open("rates.out", "w") as g:
            subprocess.run(["./candidate"], stdin=f, stdout=g, check=True)
        Path("rates.in").unlink()
        paid = {}
        for (j, m, b, r, costs), line in zip(
            series, Path("rates.out").read_text().splitlines(), strict=True
        ):
            coef = list(map(int, line.split()))
            assert min(coef) >= 0 and b >= 0 and r >= 0 and len(coef) == 12
            nz = [(i, a) for i, a in enumerate(coef) if a]
            base = up(
                max(
                    v * DEN - sum(c * x[i] for i, c in nz)
                    for x, v in zip(X, costs, strict=True)
                ),
                DEN,
            )
            cost = ceil(base + sum(c * mu[1 + i] for i, c in nz) + 128 * r * QUARTER)
            paid[j, m, b] = min(cost, paid.get((j, m, b), cost))
        old = json.loads(Path("plans" + str(h) + ".json").read_text())
        by = lambda data: min(
            (
                f + 110000 * b
                for s, j, ready, k, label, m, b, f in data
                if j == 3 and ready == 0 and k == 0 and label == "branch" and m == 0
            )
        )
        nxt = old + [[78, j, 0, 0, "branch", m, b, f] for (j, m, b), f in paid.items()]
        print(h, len(series), len(paid), by(old), by(nxt), flush=True)
        Path("more" + str(h) + ".json").write_text(json.dumps(nxt))


if __name__ == "__main__":
    assert __debug__
    prior()
    sweep()
    solve()
