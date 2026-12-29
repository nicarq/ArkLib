from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path

from polynomial import Q

assert __debug__
HERE = Path(__file__).resolve().parent
DEN = 1 << 192
UNIT = 10**9
BAND = 512 * UNIT
SAT = BAND // 40
LIMIT = 975 * 10**6


@cache
def _prices(small):
    table = (
        HERE.parent / "l3" / ("direct11.txt" if small else "direct12.txt")
    ).read_text()
    rows = [tuple(map(int, line.split())) for line in table.splitlines()]
    assert all(e == 50 * i and 0 <= v <= BAND for i, (e, v) in enumerate(rows))
    values = [v for e, v in rows]
    assert sorted(values) == values and values[-1] == BAND
    return values


def _counts(a, b):
    joint = Counter()
    deriv = Counter()
    for x, y in product(range(-8, 8), repeat=2):
        j = x * x + 2 * y * y
        joint[j] += 1
        deriv[j] += a * x * x + 2 * b * y * y
    terms = [(k, v, k * v + deriv[k]) for k, v in joint.items() if k]
    coeff = [1]
    for j in range(1, 64 * (a + 2 * b) + 1):
        step, rem = divmod(
            sum((w - j * c) * coeff[j - k] for k, c, w in terms if j >= k), j
        )
        assert not rem and step >= 0
        coeff.append(step)
    den = 16 ** (a + b)
    assert (
        sum(coeff) == den
        and 2 * sum(i * v for i, v in enumerate(coeff)) == 43 * (a + 2 * b) * den
    )
    return coeff


@cache
def _grid(n, d):
    r = 128 * n - d
    assert 0 <= r <= 128 * n
    a = min(32 * n, r)
    b = r - a
    fixed = 64 * (224 * n - a - 2 * b)
    counts = _counts(a, b)
    return fixed, counts


def _convolve(x, y):
    assert len(x) == len(y) and max(sum(x), sum(y)) < 2 * DEN
    width = 50

    def encode(v):
        return int.from_bytes(
            b"".join(t.to_bytes(width, "little") for t in v), "little"
        )

    left = encode(x)
    right = left if x is y else encode(y)
    data = (left * right).to_bytes(width * (2 * len(x) - 1), "little")
    out = [
        (int.from_bytes(data[j : j + width], "little") + DEN - 1) // DEN
        for j in range(0, len(data), width)
    ]
    return out[: len(x) - 1] + [sum(out[len(x) - 1 :])]


def _column(n, d, h, small, unit, cap):
    values = _prices(small)
    fixed, counts = _grid(n, d)
    assert cap % unit == 0
    v = [0] * (cap // unit + 1)
    first = fixed + h
    j = 0
    while j < len(counts):
        k = (first + j + 49) // 50
        stop = 50 * k - first + 1
        cost = values[min(k, len(values) - 1)]
        v[min(len(v) - 1, (cost + unit - 1) // unit)] += sum(counts[j:stop])
        j = stop
    total = 16 ** (128 * n - d)
    assert sum(v) == total
    v = [(p * DEN + total - 1) // total for p in v]
    return v


def _law(n, d, h, small, unit, planes):
    v = _column(n, d, h, small, unit, LIMIT * planes + SAT)
    assert planes in (1, 2, 4, 8)
    for _ in range(planes.bit_length() - 1):
        v = _convolve(v, v)
    return v


def _charge(n, d, h, small, unit, planes):
    v = _law(n, d, h, small, unit, planes)
    mass = sum(b * max(0, j * unit - planes * LIMIT) for j, b in enumerate(v))
    return F(mass, DEN * SAT) * F(2**32, Q) ** (128 * n - d) * (512 // planes)


def _front(n, d, small, unit, planes):
    lo, hi = -1, 1100

    def run(i):
        return _charge(n, d, 50 * i, small, unit, planes) <= F(1, 2**140)

    while hi > lo + 1:
        m = (hi + lo) // 2
        if run(m):
            lo = m
        else:
            hi = m
    assert hi < 1100 and not run(hi)
    return 50 * lo if lo >= 0 else None


def _controls():
    for a, b in product(range(3), repeat=2):
        if a + b > 3:
            continue
        exact = Counter(
            sum(v * v * (1 if i < a else 2) for i, v in enumerate(digits))
            for digits in product(range(-8, 8), repeat=a + b)
        )
        assert _counts(a, b) == [exact[j] for j in range(max(exact) + 1)]
    for x, y in product(product(range(3), repeat=3), repeat=2):
        u, v = ([j * DEN // 8 for j in z] for z in (x, y))
        exact = [0] * 3
        for i, j in product(range(3), repeat=2):
            exact[min(i + j, 2)] += u[i] * v[j] // DEN
        assert _convolve(u, v) == exact

    def cost(w):
        return sum(
            min(1, max(0, 1 - 20 * (w[0] * x + w[1] * y)))
            for x, y in [(F(2, 5), -F(2, 5)), (-F(1, 10), F(3, 10))]
        ) / F(2)

    assert min(map(cost, product([0, 1], repeat=2))) == F(1, 2)
    assert cost((1, F(3, 4))) == 0
    print("reduced controls passed", flush=True)


def _band(energy, j, d):
    n = 4 if 80 <= j < 240 else 5
    laws = [
        _column(n, d, h, j >= 80, UNIT // 10, 100 * UNIT) for h in energy[j : j + 8]
    ]
    assert len(laws) == 8
    while len(laws) > 1:
        laws = [_convolve(x, y) for x, y in zip(laws[::2], laws[1::2], strict=True)]
    tail = 0
    for i, p in reversed(list(enumerate(laws[0]))):
        tail += p
        if tail * 2**150 > DEN:
            assert i < 1000
            return i
    raise AssertionError("missing mass")


def _plane(known, free, radius, d):
    step = gcd(*free)
    cost = 31 * sum(map(abs, free))
    assert radius % max(1, step) == 0
    options = range(-radius, radius + 1, max(1, step))

    def digit(x):
        return ((x + 8 * (16**d - 1) // 15) // 16**d + 8) % 16 - 8

    parts = Counter((x, 1 if i % 4 == 0 else 2) for i, x in enumerate(known))

    @cache
    def changes(x):
        return [(digit(x + t) ** 2, abs(t)) for t in options]

    bound = 14336
    for rate in [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128]:
        if rate * cost >= bound or (rate and not cost):
            break
        bound = min(
            bound,
            rate * cost
            + sum(
                n * max(w * v - rate * t for v, t in changes(x))
                for (x, w), n in parts.items()
            ),
        )
    return bound


def _energy(col, images, other):
    energy = [224 if 80 <= j < 272 else 0 for j in range(512)]
    for h in range(30):
        live = {i % 16 for k in range(1024) for i, v in enumerate(col(h, k)) if v}
        cap = 64 * sum(8 if r % 4 == 0 else 16 for r in live)
        for j in range(8 * h, 8 * h + 8):
            energy[j] += cap
    for k, known in enumerate(images):
        free = [v for h in range(30) if h != 25 for v in col(h, k) if v]
        for d in range(3):
            energy[(3 * k + d) % 512] += _plane(known, free, other[k], d)
    return energy


def profile(col, images, other):
    energy = _energy(col, images, other)
    assert max(energy) == 45167
    assert 64 * F(2**32, Q) ** 640 / 2**150 < F(1, 2**140)
    for d in [0, 64, 72]:
        totals = [_band(energy, j, d) for j in range(0, 512, 8)]
        print(
            "defect", d, "sum and peak in tenths", sum(totals), max(totals), flush=True
        )
        assert (sum(totals) <= 4992) == (d <= 64)


if __name__ == "__main__":
    _controls()

    for n, d in [
        (5, 0),
        (4, 0),
        (5, 64),
        (5, 96),
        (5, 128),
        (5, 160),
        (5, 192),
        (4, 96),
        (5, 256),
        (5, 640),
    ]:
        print(
            n,
            d,
            [
                _front(n, d, n == 4, unit, planes)
                for unit, planes in [(25 * 10**6, 1), (25 * 10**6, 8), (10 * 10**6, 8)]
            ],
            flush=True,
        )
