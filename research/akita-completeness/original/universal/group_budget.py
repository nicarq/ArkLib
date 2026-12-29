from functools import cache
from math import isqrt

from orderprice import counts

assert __debug__
MANTISSA = 48
SUBDIVISION = 1024
L = 10**12
ROWS = [
    (2, True, True, 406, (77288, 32203, 32724, 32294, 33270)),
    (2, True, False, 385, (77624, 32343, 32835, 32430, 33345)),
    (2, False, True, 202, (32611, 32827, 77274, 32830, 32377, 32197, 78801, 32834)),
    (2, False, False, 192, (32730, 32931, 77617, 32936, 32508, 32340, 79057, 32940)),
    (1, True, True, 173, (145061, 60442, 62620, 60809, 64955)),
    (1, True, False, 153, (144986, 60411, 62737, 60813, 65078)),
]
WIDE = [(64, 0), (64, 64), (64, 37), (64, 59), (64, 16)]
SPACED = [(48, 21), (48, 16), (32, 0), (32, 16), (48, 27), (32, 32), (16, 0), (16, 16)]


def high(p):
    return (3 * p + 1) % 512 < 240


def cell(a, i, j):
    return (448 + 128 * a + 16 * i + j) % 1024


def halves(a, paired):
    if a == 4 or (paired and a == 0):
        first = list(range(4))
    else:
        h = [sum(high(cell(a, i, j)) for j in range(16)) for i in range(8)]
        first = [i + 4 * int(h[i] < h[i + 4]) for i in range(4)]
    return [first, [i for i in range(8) if i not in first]]


def parts(size, wide):
    seen = []
    if wide:
        rows = range(4 if size == 2 else 8)
    else:
        assert size == 2
        rows = range(1, 5)
    for a in rows:
        if wide:
            groups = halves(a, size == 2)
        else:
            halves_here = [range(4), range(4, 8)] if a == 4 else [range(8)]
            groups = [
                [i for i in half if (28 + 8 * a + i) % 64 % 3 == r]
                for half in halves_here
                for r in range(3)
            ]
        for group in groups:
            assert len(group) == len({i % 4 for i in group})
            ps = [cell(a, i, j) for i in group for j in range(16)]
            for b in range(size):
                assert len({(p + 512 * b) % 1024 >= 448 for p in ps}) == 1
            assert size == 1 or all(high(p) == high(p + 512) for p in ps)
            seen.extend(p % (1024 // size) for p in ps)
            yield len(ps), sum(map(high, ps))
    assert sorted(seen) == list(range(1024 // size))


def mantissa(i):
    v = 1 << (MANTISSA * SUBDIVISION + i)
    x = v
    for _ in range(10):
        x = isqrt(x)
    assert x**SUBDIVISION <= v < (x + 1) ** SUBDIVISION
    return x + 1


BASE = [mantissa(i) for i in range(SUBDIVISION)]


@cache
def law(size):
    raw = counts(size, size * 14336 + 1)
    assert sum(raw) == 1 << (512 * size)
    return [(x - 4816 * size, p) for x, p in enumerate(raw) if p]


def upper_log(x):
    i = x.bit_length() - 1
    y = (x << 64 >> i) + 1
    return (i - 64) * SUBDIVISION + (y**SUBDIVISION).bit_length()


@cache
def tilt(size, pos, w, t):
    z = 0
    for e, p in law(size):
        if pos:
            e = max(0, e)
        k = -(-e * e * w * t * SUBDIVISION // L)
        i, j = divmod(k, SUBDIVISION)
        z += (p * BASE[j]) << i
    return upper_log(z) - (512 * size + MANTISSA) * SUBDIVISION


def limits(size, wide, pos, bits, slopes):
    g = list(parts(size, wide))
    price = dict(zip(WIDE if wide else SPACED, slopes, strict=True))
    caps = []
    for n, c in g:
        t = price[n, c]
        z = bits * SUBDIVISION
        if c:
            z += c * tilt(size, pos, 60, t)
        if c < n:
            z += (n - c) * tilt(size, pos, 25, t)
        caps.append(-(-z * L // (t * SUBDIVISION)))
    target = 21200 * 2056**2 if size == 2 else 42400 * 1028**2
    assert sum(caps) <= target
    print(size, wide, pos, bits, len(caps), sum(caps), target, flush=True)


if __name__ == "__main__":
    for row in ROWS:
        limits(*row)
