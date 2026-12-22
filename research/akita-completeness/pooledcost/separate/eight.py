import json
from collections import Counter
from decimal import Decimal, Inexact, Rounded, localcontext
from pathlib import Path

from offers import CELLS, LIMIT, UNIT, source

DENSITY = 201, 200
TAIL = 7600
DEN = 10**24
T = 2**63
WORDS = 8


def grid():
    hist = [1]
    for j in range(128):
        w = 1 + (j % 4 != 0)
        f = [0] * (len(hist) + 64 * w)
        for d in range(-8, 8):
            for i, u in enumerate(hist):
                f[i + d * d * w] += u
        hist = f
    assert len(hist) == LIMIT + 1 and sum(hist) == 2**512
    return hist


def power(table, h):
    hist = Counter()
    for j, v in enumerate(h):
        hist[table[j if j < TAIL else LIMIT]] += v
    base = table[LIMIT]
    atom = {k: -(-v * DEN // 2**512) for k, v in hist.items() if k < base}
    tail = -(-WORDS * hist[base] * DEN // 2**512)
    width = 25 * WORDS
    assert sum(atom.values()) ** WORDS < 10**width
    with localcontext() as ctx:
        ctx.prec = width * (WORDS * max(atom) + 1)
        ctx.Emax = ctx.prec + 5
        ctx.traps[Rounded] = ctx.traps[Inexact] = True
        v = Decimal(
            "".join(f"{atom.get(k, 0):0{width}d}" for k in range(max(atom), -1, -1))
        )
        s = str(v**WORDS).zfill(ctx.prec)
    assert len(s) == ctx.prec and s.isdigit()
    distribution = [
        (len(s) // width - 1 - t // width, int(s[t : t + width]))
        for t in range(0, len(s), width)
    ]
    assert sum(v for _, v in distribution) == sum(atom.values()) ** WORDS
    assert sum(y * v for y, v in distribution) == WORDS * sum(
        y * v for y, v in atom.items()
    ) * sum(atom.values()) ** (WORDS - 1)
    return [(base * WORDS, tail * DEN ** (WORDS - 1))] + [
        (y, v) for y, v in distribution if v
    ]


def upper(hist):
    num, den = DENSITY
    den *= DEN**WORDS
    cuts = []
    heights = []
    total = 0
    for y, v in hist:
        total += v
        x = -(-total * num * T // den)
        if x and (not cuts or x > cuts[-1]):
            cuts.append(min(T, x))
            heights.append(y)
        if x >= T:
            break
    assert cuts[-1] == T
    return cuts, heights


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert UNIT == 1000
    prices = source(
        "offers.json",
        "9cc70d36def21a375c2efd5c402611cacd84c173484f0d186e3682249e98623c",
    )
    assert len(prices) == len(CELLS)
    h = grid()
    rows = []
    for i, table in enumerate(prices):
        terms = power(table, h)
        cuts, heights = upper(terms)
        print(
            "class, atoms, steps, upper tail atom, last value",
            i,
            len(terms),
            len(cuts),
            cuts[0],
            heights[-1],
        )
        rows.append([cuts, heights])
    Path("grids.json").write_text(json.dumps(rows))


if __name__ == "__main__":
    main()
