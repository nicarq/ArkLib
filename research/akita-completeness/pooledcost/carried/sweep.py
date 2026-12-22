from guide import *
from itertools import product


windows = json.load(open("bands.json"))


def mids():
    for u, v, vals in windows:
        yield u, envelope([(896 * j, b) for j, b in enumerate(vals + [0])])


def middle4():
    return list(mids())[-1][1]


@cache
def paired_inputs():
    with open("opposite.json") as src:
        rows = json.load(src)
    out = []
    for lo, hi, knots in rows:
        assert lo == len(out) * 8 and hi == min(lo + 8, 129)
        out.append((lo, hi, envelope([(224 * t, price) for t, price in knots])))
    assert len(out) == 17
    return out


def lows():
    marker = low(-3)
    for hits, chosen in [(0, True), (1, False), (1, True), (2, False)]:
        L = ([marker] * hits) + [low(-1)] * (2 - hits - int(chosen))
        for lo, hi, cost in paired_inputs() if chosen else [(0, 1, None)]:
            yield hits, chosen, lo, hi, L + ([cost] if chosen else [])


def data(highBound, tag):
    lower = list(lows())
    guide, t = quotes()
    with open(f"{tag}.in", "w") as f:
        for r in list(guide) + t:
            print(*r, file=f)
        for h, c, l, r, L in lower:
            for U, M in mids():
                atoms = combine(M, highBound, *L)
                print(h, int(c), l, r, U, len(atoms), file=f)
                print(*[x for kv in atoms for x in kv], file=f)


def gettable(tag):
    return [list(map(int, line.split())) for line in open(tag + ".out")]
