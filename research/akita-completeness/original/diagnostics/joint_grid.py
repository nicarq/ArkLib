from functools import cache
from itertools import pairwise, product

from affine_profile import _conv, _single
from joint_blocks import _grid
from polynomial import Q
from shift_budget import BAND, _prices

assert __debug__


@cache
def _tails(m):
    c = _single(2)
    if m == 2:
        c = _conv(c, c)
    den = 1 << (384 * m)
    assert len(c) == 14336 * m + 1 and sum(c) == den
    acc = [0] * (len(c) + 1)
    for y in range(len(c) - 1, -1, -1):
        acc[y] = acc[y + 1] + c[y]
    e = [0] * len(acc)
    for y in range(len(c) - 1, -1, -1):
        e[y] = e[y + 1] + acc[y]
    start = (-14336 * (2 - m)) % 50 + 1
    s = [(0, den)]
    for y in range(start, len(c), 50):
        v = min((e[y - j + 1] + j - 1) // j for j in range(1, min(y, 160) + 1))
        s.append((y, min(s[-1][1], v)))
        assert s[-1][1] >= acc[y]
    s.append((len(c), 0))
    return [(i, x - y) for (i, x), (_, y) in pairwise(s)]


def _unit(z, m, u, subtract=False):
    assert z % 50 == 0
    v = [_prices(s) for s in [False, True]]
    top = [a[(z + 28672 + 49) // 50] for a in v]
    nums = []
    for y, p in _tails(m):
        j = (z + 14336 * (2 - m) + y + 49) // 50
        val = max(a[j] - (t if subtract else 0) for a, t in zip(v, top))
        nums.append((p, -((-val) // u)))
    k = -min(e for p, e in nums)
    assert k <= 1024 and all(e + k >= 0 for p, e in nums)
    return (
        sum(p << (e + k) for p, e in nums),
        k + m * 384,
        80 * top[0] + 432 * top[1] - BAND * 39 // 40,
    )


def _cutoff(z, m, u, n, swap=False):
    a, k, extra = _unit(z, m, u, swap)
    b = (-extra // (2 * u) + 1) if swap else ((975000000 * n) // u + 1)
    mass = a**n
    bits = k * n + b - mass.bit_length()
    assert mass < 2 ** (k * n + b - bits)
    d = (bits - 177) // 32
    return bits, d


def _order():
    even = sorted((x * x for x in range(-8, 8, 2)), reverse=True)
    odd = sorted((x * x for x in range(-7, 8, 2)), reverse=True)
    assert all(sum(even[:i]) >= sum(odd[:i]) for i in range(9))
    for weights in [(1, 2), (1, 1, 2)]:

        def knots(bits, weights=weights):
            return sorted(
                (
                    sum(w * x for w, x in zip(weights, xs, strict=True))
                    for xs in product(*(odd if b else even for b in bits))
                ),
                reverse=True,
            )

        base = knots([0] * len(weights))
        for bits in product(range(2), repeat=len(weights)):
            d = 0
            for x, y in zip(base, knots(bits), strict=True):
                d += x - y
                assert d >= 0


def _profiles():
    assert (2**32) ** 32768 < 2 * Q**32768
    assert 512 * 512 * 511 < 2**27
    lines = [
        (1, 25950, 2050000, 32, 7156, 218),
        (1, 30000, 4700000, 32, 2888, 84),
        (1, 32000, 8000000, 32, 1061, 27),
        (1, 33000, 11300000, 32, 476, 9),
        (1, 34000, 21000000, 64, 195, 0),
        (2, 33000, 4100000, 1, 209, 1),
        (2, 35000, 5300000, 16, 2314, 66),
        (2, 38000, 7800000, 16, 1163, 30),
        (2, 40000, 10600000, 16, 569, 12),
        (2, 42000, 18000000, 32, 328, 4),
        (2, 42500, 22000000, 64, 381, 6),
        (2, 43000, 28000000, 128, 324, 4),
    ]
    for m, z, u, n, b, d in lines:
        assert _cutoff(z, m, u, n, z == 25950) == (b, d)
        assert 32 * d + 177 <= b < 32 * (d + 1) + 177
        assert n * m * 128 <= 32768
        print("cells", m, "offset", z, "columns", n, "grid bits", b, "lost words", d)


def _chords():
    a = 0
    for small, n in [(False, 80), (True, 432)]:
        v = _prices(small)
        top = v[(25950 + 28672 + 49) // 50]
        a += n * top
        for x in range(14337):
            assert v[(25950 + 14336 + x + 49) // 50] <= top - 66621 * (14336 - 21 - x)
    loss = 64 * 21 + (a - 39 * BAND // 40 - 1) // 66621
    assert loss == 233646 and 64 * 14336 - loss > 64 * 10685
    for h, t, b in [(88, 7241, 635), (35, 10685, 3738)]:
        p, q = _grid(h, t)
        assert 2**b * p**32 < q**32
        print("linear bound", t, "grid bits", b, "lost words", (b - 177) // 32)


if __name__ == "__main__":
    _order()
    _chords()
    _profiles()
