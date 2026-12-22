from ratebook import *
from sparse_profile import norm_up, tailcap
from itertools import product
from collections import defaultdict
from layout import band
from pathlib import Path
from functools import cache

SLEW = (5, 6, 7, 8)
LEVELS = [*range(25000, 850001, 25000), 860160]


@cache
def universal_h(k):
    t, v = norm_up(8 * k)
    return centered(296 + up(1286 * k, 10**6), 28672, v, t)


def emit():
    guide, t = quotes()
    L = list(lows())
    highs = [(h, universal_h(h)) for h in LEVELS]
    chosen = [(0, middle4())]
    with open("universal.in", "w") as f:
        for r in list(guide) + t:
            print(*r, file=f)
        for k, hp in highs:
            for ah, c, l, r, L0 in L:
                for u, md in chosen:
                    atoms = combine(md, hp, *L0)
                    print(ah, int(c), l, r, k, len(atoms), file=f)
                    print(*[x for kv in atoms for x in kv], file=f)
    with open("universal.in") as f, open("universal.out", "w") as z:
        subprocess.run(["./sweep"], stdin=f, stdout=z, check=True)
    Path("universal.in").unlink()


def envelope_costs():
    db = defaultdict(lambda: -(10**15))
    with open("universal.out") as f:
        for text in f:
            h, c, l, r, u, s, *cost = map(int, text.split())
            if s not in SLEW:
                continue
            g = 3 if h == 2 else h + c * h
            for i, y in enumerate(cost):
                k = s, g, l, r, u, i
                db[k] = max(db[k], y)
    return db


def lines():
    db = envelope_costs()
    vals = {}
    cr = []
    for s in SLEW:
        for g, i in product(range(4), range(4)):
            for b in (
                [0, 200, 400, 600, 800, 1000, 1200, 1500, 2000, 2500, 3000, 4000]
                if g <= 2
                else [0, 100, 200, 300]
            ):
                a = [0] * 129
                for h in range(129):
                    x = h // 8 * 8 if g in [0, 2] else 0
                    y = min(129, x + 8) if g in [0, 2] else 1
                    a[h] = max(
                        db[s, g, x, y, u, i] - b * prev
                        for u, prev in zip(LEVELS, [0] + LEVELS)
                    )
                    assert a[h] > -2 * 10**8
                for k in range(3):
                    v = dual(a, k) if g in [0, 2] else a[0]
                    vals[s, g, i, k, b] = v
                    cr.append([s, g, i, k, b, v])
            print("verified", s, g, i, flush=True)
    with open("universal.json", "w") as f:
        json.dump(cr, f)


@cache
def high_active(A, p):
    total = 0
    high = ceil(Q(224 * 31 * 16 * (sum(r % 8 in A for r in range(109)) + 1), 14400))
    for j in range(p, 30720, 512):
        if j < 12288:
            total += [7168, 4840, high][(j // 16) % 3]
        elif j < 15808:
            r = (j - 12288) // 32
            if r % 8 in A or r == 109:
                total += 4817
        elif j < 29888:
            r = (j - 15808) // 128
            if r == 109:
                total += 14336
            elif r % 8 in A:
                total += 4817
        else:
            total += tailcap(j - 29696)[0]
    return total


if __name__ == "__main__":
    if sys.argv[1] == "emit":
        emit()
    elif sys.argv[1] == "lines":
        lines()
