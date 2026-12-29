from fractions import Fraction as F
from functools import cache
from itertools import accumulate, combinations, product
from math import comb

assert __debug__


def cylinders(n, taps, size):
    assert 0 < size <= comb(n, taps)
    forced = []
    while size:
        while comb(n, taps) > size:
            n -= 1
        yield n, taps, tuple(forced)
        size -= comb(n, taps)
        forced.append(n)
        taps -= 1


SUPPORTS = tuple(cylinders(128, 31, 2**98))


def inclusion(sites):
    return sum(
        comb(n - t, k - t)
        for n, k, h in SUPPORTS
        if all(i < n or i in h for i in sites)
        if (t := sum(i < n for i in sites)) <= k
    )


@cache
def rates():
    single = F(max(inclusion([i]) for i in range(128)), 2**98)
    pair = F(max(map(inclusion, combinations(range(128), 2))), 2**98)
    return single, max(single**2, pair)


def gram(cells, taps, single, pair):
    n = len(cells[0][0])
    e = linear = cross = 0
    for row in cells:
        totals = list(map(sum, zip(*row, strict=True)))
        e += sum(x * x for col in row for x in col)
        trace = sum(totals)
        for z in reversed(totals):
            linear += trace**2
            trace -= 2 * z
    for h, row in enumerate(cells):
        for k in range(h + 1):
            for i in range(int(h == k), n):
                dot = sum(
                    x * b[j - i] * (1 if j >= i else -1)
                    for a, b in zip(row, cells[k], strict=True)
                    for j, x in enumerate(a)
                )
                cross += n * dot**2 * (1 if h == k else 2)
    return taps * e, single * linear, 2 * pair * cross


def reduced():
    cells = [[[1, 0, -2, 2], [-1, 1, 1, 0]], [[0, 3, 1, 1], [2, -2, 0, 1]]]
    choices = [
        (i, s) for i in combinations(range(4), 2) for s in product([-1, 1], repeat=2)
    ]
    energies = []
    for words in product(choices, repeat=2):
        energies.append(
            sum(
                (
                    sum(
                        z * row[c][j - i] * (1 if j >= i else -1)
                        for row, (ix, signs) in zip(cells, words, strict=True)
                        for i, z in zip(ix, signs, strict=True)
                    )
                    + 3
                )
                ** 2
                for c in range(2)
                for j in range(4)
            )
        )
    mu = F(sum(energies), len(energies))
    var = sum((x - mu) ** 2 for x in energies) / len(energies)
    a, b, c = gram(cells, 2, F(1, 2), F(1, 4))
    assert mu == a + 8 * 9 and var == F(4352, 3) and var < 36 * b + c
    assert sum(comb(n, k) for n, k, _ in SUPPORTS) == 2**98
    assert sum(inclusion([i]) for i in range(128)) == 31 * 2**98
    assert sum(map(inclusion, combinations(range(128), 2))) == 465 * 2**98
    print("reduced", len(energies), mu, var, 36 * b + c, flush=True)


@cache
def _signed(values, extra):
    k = 31 - len(extra)
    a = [1] + [0] * k
    for i, v in enumerate(values):
        for j in range(min(i + 1, k), 0, -1):
            a[j] += (a[j - 1] << (144 * (2 - v))) + (a[j - 1] << (144 * (2 + v)))
    z = a[k]
    for v in extra:
        z = (z << (144 * (2 - v))) + (z << (144 * (2 + v)))
    return z


def _unpack(z, size, n):
    raw = z.to_bytes(size * n, "little")
    return [
        int.from_bytes(raw[i : i + size], "little") for i in range(0, len(raw), size)
    ]


@cache
def _tails(row, copies):
    weights = _unpack(row, 18, 125)
    assert sum(weights) == 2**129 and weights == weights[::-1]
    size = 129 * copies // 8 + 1
    power = (
        int.from_bytes(b"".join(x.to_bytes(size, "little") for x in weights), "little")
        ** copies
    )
    ys = _unpack(power, size, 124 * copies + 1)
    cdf = list(accumulate(ys, initial=0))
    assert cdf[-1] == 2 ** (129 * copies) and ys == ys[::-1]

    def through(z):
        return cdf[min(len(ys), max(0, z // 8 + 62 * copies + 1))]

    return [cdf[-1] - through(495 - s) + through(-529 - s) for s in range(-2976, 2977)]


def envelope(packed, copies, slopes):
    assert len(packed) == 128 and all(abs(x) <= 16 and x % 8 == 0 for x in packed)
    base = 0
    costs = {v: 0 for v in slopes}
    squares = [(2 * s + 33) ** 2 for s in range(-2976, 2977)]
    den = 2 ** (129 * copies)
    for r in range(128):
        mag = [abs(packed[r - i]) // 8 for i in range(128)]
        row = sum(
            _signed(tuple(sorted(mag[:n])), tuple(sorted(mag[i] for i in h)))
            for n, _, h in SUPPORTS
        )
        tails = _tails(row, copies)
        base += tails[2976]
        for v in costs:
            costs[v] += min(
                4 * 10**9 * p - v * z * den for p, z in zip(tails, squares, strict=True)
            )
    return F(base, den), {v: F(w, 4 * 10**9 * den) for v, w in costs.items()}


def gap(cells, intercepts, t=F(32, 1000)):
    m, a, b = gram(cells, 31, *rates())
    n = len(cells[0])
    for v, alpha in intercepts.items():
        slope = F(v, 10**9)
        mu = n * alpha + slope * (m + F(33**2, 4) * 128 * n)
        var = slope**2 * (b + 33**2 * a)
        yield v, mu, var, ((1 - mu + t) ** 2 + var) / (4 * t)
