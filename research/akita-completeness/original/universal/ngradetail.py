from functools import cache
from math import ceil

from ncall import B
from ncjoint import L, coeff, dist, ln, run, w
from ngradebetter import D, json, knots, sys

bands = tuple(zip(knots, knots[1:] + (26000,)))
slopes = tuple(range(0, 2201, 100))
events = (0, 12, 26, 35, 45, 55, 70, 80, 90, 100, 110, 120, 140)
profiles = {23: (1, 2, 4, 6, 8, 12, 16), 29: (1, 2, 3, 4, 6, 10)}


def indices(x):
    y = {}
    return [y.setdefault(repr(t), len(y)) for t in x]


@cache
def get(side, r, actual=False):
    if r == 1:
        side = 29
    with open(f"n{'a' if actual else 'b'}{side}-{r}.json") as f:
        geo, _, _, caps, rows = json.load(f)
    return indices(geo), caps, rows


@cache
def norm(b, c, r):
    assert c <= 2**b
    lo = 0
    hi = 1 << ((b + r - 1) // r + 128)
    while hi - lo > 1:
        t = (lo + hi) // 2
        if (t**r) * c < 1 << (128 * r + b):
            lo = t
        else:
            hi = t
    return hi


@cache
def slots(side, rs, actual):
    return list(zip(*(get(side, r, actual)[0] for r in rs)))


def merge(side, b, c, which, actual=False):
    rs = ({23: (1, 2, 4, 6, 9, 12), 29: (1, 2, 3, 4, 6, 9)} if actual else profiles)[
        side
    ]
    g = slots(side, rs, actual)
    ix = indices(g)
    kinds = [g[ix.index(i)] for i in range(max(ix) + 1)]
    h = [(norm(b, c, r), get(side, r, actual)[which]) for r in rs]
    data = {}
    for n in knots:
        u = [(a, v[str(n)]) for a, v in h]

        def single(k, u=u):
            rows = [[a * t for t in x[j]] for j, (a, x) in zip(k, u)]
            return [((min(w) + (1 << 128) - 1) >> 128) for w in zip(*rows)]

        data[n] = [single(k) for k in kinds]
    counts = [
        sum(w(t) if which == 2 else 1 for t, i in enumerate(ix) if i == j)
        for j in range(len(kinds))
    ]
    return data, counts


offsets = (0,) + B[:-1]


def limit(row):
    q = 2**32 - 99

    def test(h):
        def up(d):
            return max(z * (h + d - a) for z, a in zip(row, offsets))

        y = max(
            up(16) * q**4,
            sum(up(d * d) for d in range(-8, 8)) * 2**28 * q**3 + 12 * up(64),
        )
        return -(-y // (h * q**4))

    return min(
        test(h)
        for h in (
            2,
            4,
            6,
            8,
            10,
            12,
            14,
            16,
            18,
            20,
            22,
            24,
            28,
            32,
            36,
            40,
            46,
            50,
            54,
        )
    )


def cprice(side, b, c, actual=False):
    data, counts = merge(side, b, c, 1, actual)
    return {
        n: min(2**192, sum(limit(row) * p for row, p in zip(rows, counts)))
        for n, rows in data.items()
    }


def bits(x):
    a = ln(x)
    return ceil(a * 100 / (L if a < 0 else D(".6931471805599453")))


def panel(side, b, c, tail):
    print("branch", side, b, c, flush=True)
    u = cprice(side, b, c)
    if tail:
        return u, {}
    data, counts = merge(side, b, c, 2)
    costs = run(data, 11500, counts=counts)
    tab = {}
    for n, m in bands:
        z = dist(costs, 11500, m, D(u[n]) / 2**192)
        tab[n] = [sum(a * coeff(t, s) for t, a in z.items()) / 2**256 for s in slopes]
    return u, tab


def both(b, tail=False):
    if b == 0:
        cases = [(29, 1)]
    else:
        cases = [(23, 10), (29, 5)]
    out = [(D(c) / 2**b, *panel(side, b, c, tail)) for side, c in cases]
    print(
        "b",
        b,
        "M",
        *[bits(sum(w * u[n] / 2**192 for w, u, _ in out)) for n in knots],
        flush=True,
    )
    if tail:
        return
    print("b", b, "s", *slopes)
    tab = {}
    for n, m in bands:
        v = [bits(sum(w * t[n][i] for w, _, t in out)) for i in range(len(slopes))]
        tab[n] = v
        print("b", b, n, m, *v, flush=True)
    with open(f"ngradetail-{b}.json", "w") as f:
        json.dump(tab, f)


if __name__ == "__main__":
    tail = sys.argv[1] == "m"
    for b in map(int, sys.argv[2:]):
        both(b, tail)
