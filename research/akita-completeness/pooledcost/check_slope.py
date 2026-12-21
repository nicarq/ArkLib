import json
import sys
from ast import Assign, literal_eval, parse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import ceil
from pathlib import Path

from cover import layouts

if not __debug__:
    raise RuntimeError("Assertions required")

source = Path(__file__).resolve().parent
levels, tables, bands = json.loads(Path(sys.argv[1]).read_text())
assert (
    sha256(json.dumps([levels, tables]).encode()).hexdigest()
    == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
)
assert bands == [0] * 80 + [1] * 160 + [2] * 32 + [3] * 240
(coefs,) = [
    literal_eval(x.value)
    for x in parse((source.parent / "collective/mixture.py").read_text()).body
    if isinstance(x, Assign) and getattr(x.targets[0], "id", "") == "COEFFICIENTS"
]
radix = 1 << 520
half = (
    sum(radix ** (i * i) for i in range(-8, 8)) ** 16
    * sum(radix ** (2 * i * i) for i in range(-8, 8)) ** 48
)


def expansion(p, n):
    data = p.to_bytes(65 * n, "little")
    return [int.from_bytes(data[i : i + 65], "little") for i in range(0, len(data), 65)]


a = expansion(half, 7169)
v = expansion(half**2, 14337)
assert sum(a) == 1 << 256 and sum(v) == 1 << 512
assert sum(t * n for t, n in enumerate(v)) == 4816 << 512
rho = Fraction(2808871581174123365179, 11092971200000000000)
den = 1000 * 400**4
digs = Fraction(1003291, 10**6) * Fraction(2**32, 2**32 - 99) ** 1280
d = Fraction(15037, 25000)
gap = 512000000000 - Fraction(3, 5) * 509958579976
knee = (
    7726610880 + (Fraction(4, 3) * gap - Fraction(3142984234352237324, 48828125)) / rho
)
qs = {}
premium = {}
for i, p in enumerate(tables):
    m = 4 if i == 1 else 5
    x0, x1, x2, x3, x4 = coefs[i]
    quart = [
        (((x4 * z + 400 * x3) * z + 400**2 * x2) * z + 400**3 * x1) * z + 400**4 * x0
        for z in range(-4816, 9521)
    ]
    ca = ceil(Fraction(sum(x * n for x, n in zip(p, v)), 1 << 512))
    cb = ceil(Fraction(sum(x * n for x, n in zip(p[::2], a)), 1 << 256))
    cc = ceil(Fraction(sum(x * n for x, n in zip(quart, v)), den << 512))
    B = max(cc * den, quart[0])
    level = [max(0, y - B, (x - ca) * den) for y, x in zip(quart, p)]
    premium[i] = (
        Fraction(sum(max(0, x + 1 - cb) * n for x, n in zip(p[::2], a)), 1 << 256) / rho
    )
    for k in range(1, 4):
        target = 4816 * k // m
        slope = p[target + 1] - p[target]
        shift = max(slope * u - m * (p[u // m] - p[0]) for u in range(14336 * m + 1))
        assert shift >= max(k * (slope * u - p[u] + p[0]) for u in range(14337))
        unit = rho.numerator * den
        total = sum(
            n * (max(0, 6200 - t) * slope * unit + y * rho.denominator)
            for t, (y, n) in enumerate(zip(level, v))
        )
        qs[i, k] = (6200 * k * slope - shift, Fraction(total * k, unit << 512))


def patterns(simple):
    for b in (None, 19) if simple else range(16, 23):
        yield (12,) if b is None else (12, b), ()
    if not simple:
        for b in (*range(6), *range(23, 29)):
            yield (12,), tuple(range(10 * b + 4, 10 * b + 10))
    for w in range(19, 23):
        base = (13, w)
        for b in range(23, 28):
            yield base + (14, b), ()
            if b < 27:
                yield base + (14, b, b + 1), ()
        yield base + (27, 28), ()
        for b in (27, 28):
            if b == 27 and not simple:
                for response in range(6, 10):
                    yield (
                        base + (b,),
                        (154, 156, 157, 158, 159)
                        + tuple(response * 10 + t for t in range(6, 10)),
                    )
            else:
                yield (
                    base + (b,),
                    ((154, 156, 157, 158, 159) if b == 27 else (154, 155, 158, 159)),
                )
            for z in (0, 1, 2, 3, 4, 5, 10, 11):
                yield base + (b, z), ()
        for z in range(6) if simple else (0,):
            yield base + (z,), tuple(range(154, 160))
        if not simple:
            yield base, tuple(range(154, 160)) + tuple(range(294, 300))


for simple in (False, True):
    scores = []
    for blocks, partial in patterns(simple):
        rows = [x for x in range(300) if x // 10 in blocks or x in partial]
        assert len(rows) == len(blocks) * 10 + len(partial)
        count = Counter()
        halves = Counter()
        for row, j in product(rows, range(8)):
            address = 3312 + 8 * row + j
            count[address % 512] += 1
            if row // 10 in (0, 1, 2, 3, 4, 5, 10, 11):
                halves[bands[address % 512]] += 1
        cap = 0
        deficit = sum(n * premium[i] for i, n in halves.items())
        for (i, k), n in Counter((bands[j], x) for j, x in count.items()).items():
            z, y = qs[i, k]
            cap += n * z
            deficit += n * y
        if 19 in blocks:
            assert cap <= 28000000000
            deficit += 28000000000 - cap
            cap = 28000000000
        assert 3 * rho * (512000000000 - d * (knee + cap)) >= gap * d
        scores.append(
            (cap - ceil(deficit * digs), cap, ceil(deficit * digs), blocks, partial)
        )
    saving = min(scores)[0]
    bound = Fraction(1000, 199) / gap * (
        512000000000 - d * (knee + saving) + d * 1280 * Fraction(201, 200) / rho
    ) + 13 * (Fraction(1, 2**76) + Fraction(1, 2**90))
    print(
        "simple",
        simple,
        "layouts",
        len(scores),
        "minimum",
        min(scores),
        "ppb",
        ceil(10**9 * bound),
    )
    assert len(scores) == (138 if simple else 151)
    assert saving == (2023704410 if simple else 2292322706)
    assert ceil(10**9 * bound) == (12332896656 if simple else 12328955858)

packed = {
    tuple(
        sorted(
            [10 * b + j for b in blocks for j in range(10)]
            + [10 * b + j for b, rows in extras for j in rows]
        )
    )
    for blocks, extras in layouts()
}
expected = {
    tuple(sorted([10 * b + j for b in blocks for j in range(10)] + list(extra)))
    for blocks, extra in patterns(False)
}
assert packed == expected and len(packed) == 151
print("All 151 physical row sets matched")
