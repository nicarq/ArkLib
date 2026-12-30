from functools import cache
from math import comb, gcd
from random import Random

from dense import pack
from physical import later
from polynomial import Q

assert __debug__


def _rotate(x, i, n):
    return ((x << i) | (x >> (n - i))) & ((1 << n) - 1)


def _multiply(x, y, n):
    z = 0
    for i in range(n):
        if (y >> i) & 1:
            z ^= _rotate(x, i, n)
    return z


def _rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def _choose(x, y):
    n = len(x)
    tests = [u ^ v for u, v in zip(x, y, strict=True)]
    assert _rank(tests) == n
    keep = []
    for i in range(n):
        tests[i] = x[i]
        keep.append(_rank(tests) == n)
        if not keep[-1]:
            tests[i] = y[i]
            assert _rank(tests) == n
    return keep


def _check_split(h, w):
    n = 2 * h
    assert w.bit_count() % 2
    d = [
        _rotate(w, i + j * h, 4 * n) ^ _rotate(w, i + (8 - j) * h, 4 * n)
        for i in range(h)
        for j in (1, 2, 3)
    ]
    cols = [sum((x >> i & 1) << j for j, x in enumerate(d)) for i in range(4 * n)]
    b = [cols[i] ^ cols[i + 2 * n] for i in range(n)]
    c = [cols[i] ^ cols[i + n] for i in range(n)]
    v = [z & sum(1 << (3 * i + 1) for i in range(h)) for z in c]
    assert _rank(d) == 3 * h and _rank(b) == _rank(v) == h
    assert _rank(b + c) == n
    assert all(b[i] == cols[i + n] ^ cols[i + 3 * n] for i in range(n))
    first = _choose(b, v)
    direct = _choose(
        c, [(t ^ a if e else 0) for a, t, e in zip(b, c, first, strict=True)]
    )
    seen = set()
    for side in (0, 2):
        indices = [
            i + n * ((int(not pick) + j + side) % 4)
            for i, pick in enumerate(direct)
            for j in range(2)
        ]
        assert _rank(cols[i] for i in indices) == 3 * h
        assert _rank(cols[i] for i in indices if i % 4 == 0) >= 3 * h // 4
        assert not seen.intersection(indices)
        seen.update(indices)
    assert seen == set(range(4 * n))
    return all(direct)


def _small():
    strict = 0
    for w in range(1, 256):
        if w.bit_count() % 2 == 0:
            continue
        _check_split(1, w)
        basis = [_rotate(w, j, 8) ^ _rotate(w, 8 - j, 8) for j in (1, 2, 3)]
        check = [0]
        for row in basis:
            check.extend([v ^ row for v in check])
        inputs = [
            i for i in range(256) if all((i & u).bit_count() % 2 == 0 for u in basis)
        ]
        assert len(inputs) == 32
        for y in range(256):
            direct = sum(7 ** (8 - (i ^ y).bit_count()) for i in inputs)
            sign = sum(
                (-1) ** ((i & y).bit_count())
                * 3 ** i.bit_count()
                * 4 ** (8 - i.bit_count())
                for i in check
            )
            assert direct == sign * 32
            top = 32 * 4**2 * (4**2 + 3**2) ** 3
            assert 0 < direct <= top
            strict += direct < top
    count = sum(_check_split(2, w) for w in range(1 << 16) if w.bit_count() % 2)
    assert count == 8192
    print("eight sites", 128 * 256, "strict", strict, "sixteen sites", 32768, count)


def _physical():
    for r in range(128):
        row = pack([int(i == r) for i in range(128)])
        assert all(
            (row[i + j * 16] + row[i + (8 - j) * 16]) % 2 == 0
            for i in range(16)
            for j in (1, 2, 3)
        )
    rng = Random(601)
    tests = [0, 2**129 - 1, *(rng.getrandbits(129) for _ in range(100))]
    for code in tests:
        m = later(code)
        adjoint = sum((m[-i] % 2) << i for i in range(128))
        inverse = 1
        p = adjoint
        for _ in range(7):
            inverse = _multiply(inverse, p, 128)
            p = _multiply(p, p, 128)
        assert p == _multiply(inverse, adjoint, 128) == 1
        _check_split(16, inverse)
    print("stock masks", len(tests))


@cache
def _moment(a, d, mode):
    value = 1
    for w, count in ((1, 1), (2, 3)):
        p, q = [
            sum(a ** (w * i * i) * d ** (w * (64 - i * i)) for i in range(-8 + j, 8, 2))
            for j in range(2)
        ]
        assert p >= q
        if mode == "split":
            value *= ((p + q) ** 8 * (2 * (p * p + q * q)) ** 12) ** count
        elif mode == "even":
            value *= (2 * p) ** (count * 32)
        elif mode == "pivot":
            value *= (p + q) ** (32 if w == 1 else 48) * (2 * p) ** (
                0 if w == 1 else 48
            )
        else:
            assert mode == "independent"
            value *= (p + q) ** (32 * count)
    return value


def _bits(t, n, step, mode="split"):
    assert 0 <= t <= 14336 * n
    g = gcd(step, 10000)
    a, d = (10000 + step) // g, 10000 // g
    top = _moment(a, d, mode) ** n << (32 * 128 * n)
    bottom = a**t * d ** (14336 * n - t) * Q ** (128 * n) << (512 * n)
    k = bottom.bit_length() - top.bit_length()
    if top << k > bottom:
        k -= 1
    assert top << k <= bottom < top << (k + 1)
    return k


def _bound():
    even, odd = [[j * j for j in range(-8 + b, 8, 2)] for b in range(2)]
    coeff = [
        sum((x - y) * comb(x + y - 1, k) for x in even for y in odd)
        for k in range(max(even) + max(odd))
    ]
    assert sum(even) == 176 and sum(odd) == 168 and min(coeff) == 30
    assert _bits(32302, 4, 154, "even") == 143
    assert _bits(32302, 4, 168, "pivot") == 159
    assert _bits(32302, 4, 180, "independent") == 174
    groups = 0
    for n, r, upper, step, bits in (
        (4, 1, 26000, 180, 173),
        (4, 1, 24000, 210, 229),
        (4, 1, 22000, 238, 293),
        (4, 1, 20000, 268, 365),
        (4, 1, 18000, 300, 446),
        (3, 1, 17000, 232, 211),
        (3, 1, 14000, 294, 323),
        (2, 2, 20000, 268, 182),
        (2, 2, 19000, 283, 202),
        (1, 4, 12500, 410, 180),
        (1, 4, 9250, 490, 231),
    ):
        floor = (58302 - 14336 * (4 - n * r) - upper + r - 1) // r
        assert _bits(floor, n, step) == bits
        assert 14336 * (4 - n * r) + r * (floor - 1) + upper < 58302
        groups += r
        print("group size", n, "groups", r, "B", upper, "loss allowance", bits - 170)
    assert groups == 19 and groups * 512 * 511 < 2**23


def _prior():
    for period, threshold, a, bits, uniform, b, budget in (
        (1, 11700, 431, 194, 13400, 727, 326),
        (8, 12200, 491, 227, 13650, 837, 352),
        (16, 12600, 540, 256, 13900, 1000, 383),
        (32, 13350, 704, 321, 14300, 1900, 451),
    ):
        assert _bits(threshold, 1, a) == bits
        assert _bits(uniform, 1, b) == budget
        assert min(bits, budget - 129) >= 190 + 4 * period
    assert 321 >= 190 + 129
    assert 109 * 128 < 2**14
    assert 512 * 511 * (9 * 109 * 128 + 1) < 2**36
    assert 512 * 511 * (19 * 2**150 + 9 * 109 * 128 * 2**130 + 1) < 2**173
    assert 512 * 511 * ((1 << 464) + 109 * 128 * 2**321) < 2 ** (320 + 464 - 301)


if __name__ == "__main__":
    _small()
    _physical()
    _bound()
    _prior()
