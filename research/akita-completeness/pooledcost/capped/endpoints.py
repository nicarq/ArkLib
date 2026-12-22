import subprocess
from functools import cache
from math import ceil
from pathlib import Path
from time import monotonic

from guide import LINE, Q, combine, envelope, json, low, quotes, up
from sweep import middle4
from tensor import D, extras

HIGH = 860160
RANGE = (0, 360000, 470000, 600000, 760000, HIGH)
SLOPES = (78,)
FEES = (
    0,
    300,
    600,
    1200,
    2500,
    5000,
    7500,
    10000,
    15000,
    20000,
    25000,
    30000,
    40000,
    50000,
    65000,
    80000,
    100000,
    130000,
    170000,
    220000,
)
LIP = 14246000
FACTOR = Q(1774, 1000)
CAP = 28672


@cache
def middle():
    return middle4()


def coeff(h):
    mean = 296 + up(1286 * h, 10**6)
    std = ceil(Q(189, 155) * (Q(14 * 8 * h, 10**5) + 11))
    return mean, std


@cache
def packet():
    a = Q(1, 8)
    res = []
    while a < 2048:
        res.append(a)
        a *= Q(9, 8)
    for u in RANGE:
        m, s = coeff(u)
        res.append(Q(CAP - m, s))
    return sorted(res)


@cache
def high(h):
    m, s = coeff(h)
    lines = [(CAP, 0)]
    for a in packet():
        b = 1 / (4 * a)
        t = 27 * FACTOR**4 / (256 * a**3)
        lines += [
            (max(0, ceil(m + s * (a - b))), ceil(s * b * LINE)),
            (min(CAP, ceil(m + s * a)), ceil(s * t * LINE)),
        ]
    return envelope(lines)


@cache
def fee(h):
    m, s = coeff(h)
    return ceil(LIP * 27 * (s * FACTOR) ** 4 / (256 * (CAP - m) ** 3))


def lowlist():
    yield -1, low(-3)
    for h, (a, b, t) in enumerate(json.loads(Path("fine.json").read_text())):
        assert a == h and b == h + 1
        yield h, envelope([(224 * z, y) for z, y in t])


def emit():
    assert __debug__
    g, p = quotes()
    start = monotonic()
    with open("endpoint.in", "w") as f:
        for r in list(g) + p:
            print(*r, file=f)
        print(len(FEES), *FEES, file=f)
        print(len(SLOPES), *SLOPES, file=f)
        for u in RANGE:
            for t, y in [(0, low(-3)), *extras()]:
                for h, q in lowlist():
                    atoms = combine(middle(), high(u), q, *([y] if t < D else []))
                    print(
                        h,
                        t,
                        u,
                        int(t == D),
                        len(atoms),
                        *[v for pair in atoms for v in pair],
                        file=f,
                    )
            print(
                u,
                coeff(u),
                fee(u),
                len(high(u)),
                round(monotonic() - start, 2),
                flush=True,
            )
    with open("endpoint.in") as f, open("endpoint.out", "w") as out:
        subprocess.run(["./endpoint"], stdin=f, stdout=out, check=True)
    Path("endpoint.in").unlink()
    print("sweeps", round(monotonic() - start, 2), flush=True)


if __name__ == "__main__":
    emit()
