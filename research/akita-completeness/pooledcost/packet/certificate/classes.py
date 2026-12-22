import json
from functools import cache
from pathlib import Path

from guide import MASS, combine, envelope

assert __debug__


@cache
def profile(t):
    lo = t % 100
    hi = (t // 100) % 100
    power = t // 10000
    assert 1 <= lo <= hi <= 31 and 0 <= power <= 2
    return [(j - lo + 2) ** power if lo <= j <= hi else 0 for j in range(32)]


def partition(u, v, r, s, mode):
    if u < 15000:
        return 0
    if u < 22000:
        return 1
    if u < 34000:
        return 2
    if mode == 4:
        return 3
    if mode == 5:
        return 3 + int(r >= 690)
    if mode == 6:
        return 3 + int(r >= 625) + int(r >= 690)
    raise ValueError(mode)


def scan(mode):
    with open("joined.txt") as j, open("multipack.txt") as f:
        ids = list(map(int, next(f).split()))
        q = [[(i, x) for i, x in enumerate(profile(t)) if x] for t in ids]
        table = [[0] * 32 for _ in range(mode)]
        limits = [[0] * len(q) for _ in range(mode)]
        counts = [0] * mode
        for a, b in zip(j, f, strict=True):
            u, v, r, s, *w = map(int, a.split())
            h = list(map(int, b.split()))
            assert h[:4] == [u, v, r, s] and len(w) == 32 and len(h) == 4 + len(q)
            k = partition(u, v, r, s, mode)
            counts[k] += 1
            for i, g in enumerate(w):
                table[k][i] = max(table[k][i], g)
            for j, val in enumerate(h[4:]):
                alt = min(val, sum(c * w[i] for i, c in q[j]))
                limits[k][j] = max(limits[k][j], alt)
    print("class counts", counts)
    assert min(counts) > 0
    output = []
    for k, profile_prices in enumerate(table):
        step = envelope([(896 * j, x) for j, x in enumerate(profile_prices + [0])])
        atoms = combine(step)
        assert sum(m for m, y in atoms) == MASS and all(y % 896 == 0 for m, y in atoms)
        paid = [sum(m * max(y - 896 * i, 0) for m, y in atoms) for i in range(32)]
        data = []
        for t, z in zip(ids, limits[k]):
            need = sum(w * x for w, x in zip(profile(t), paid))
            d = need - 1000 * z
            if d > 0:
                assert d < 2**63
                data.append([t, d])
        print(
            "profile count",
            k,
            len(data),
            "best relative gain",
            round(
                max(
                    [d / sum(w * x for w, x in zip(profile(t), paid)) for t, d in data]
                    or [0]
                ),
                6,
            ),
        )
        output.append([atoms, data])
    Path("class-table.json").write_text(json.dumps(output))


if __name__ == "__main__":
    import sys

    scan(int(sys.argv[1]))
