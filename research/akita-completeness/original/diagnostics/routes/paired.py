import sys
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from e import P, exp_up

assert __debug__
_FIELD = 2**32 - 99
_TESTS = (
    (4, 32, 14, 5, 16),
    (4, 34, 22, 21, 49),
    (4, 36, 31, 51, 89),
    (4, 38, 42, 88, 89),
    (8, 45, 28, 68, 120),
    (8, 47, 37, 119, 120),
    (8, 54, 43, 125, 126),
)


def _kernel(d):
    k = [(i - 8)**2 for i in range(16)]
    averages = [sum(k[r::d])*d//16 for r in range(d)]
    h = [v - averages[i % d] for i, v in enumerate(k)]
    assert max(averages) == averages[0] == (24 if d == 4 else 32)
    assert max(h) == h[0]
    second = [2*h[i] - h[i-1] - h[(i+1) % 16] for i in range(16)]
    assert second == [32*(i == 0) - 2*d*(i % d == 0) for i in range(16)]
    return h


def _correlation(d, beta, tilt, cells):
    h = _kernel(d)
    t = Q(tilt, 10000)

    def moment(w):
        return max(sum(Q(exp_up(t*w*a), P) for a in h[r::d])*d/16 for r in range(d))

    one = Q(exp_up(-t*224*beta), P) * moment(1)**32 * moment(2)**96
    return one**cells * Q(2**32, _FIELD)**2048


def _bound(d, threshold, tilt, cells):
    b = _kernel(d)[0]
    gap = Q(7) if threshold == 54 else Q(1, 10)
    beta = Q((threshold - (64-b))**2, b) - gap
    assert 0 < beta < b
    tail = _correlation(d, beta, tilt, cells)
    diagonal = Q(1, 2**(98 if d == 4 else 129))
    scale = 2**200
    error = b * tail / gap
    square_root = Q(isqrt(error.numerator*scale**2//error.denominator)+1, scale)
    assert square_root**2 >= error
    return (b*diagonal / gap + square_root) / (1 - Q(47198061, 10**10))


def _audit():
    assert comb(64, 31)*comb(33, 10) >= 2**87
    assert all(comb(128, i) % 2 == 0 for i in range(1, 128))
    assert 2**32 - _FIELD == 99
    root = Q(1, 2**128) / (1 - Q(32792826, 10**10))
    for d, threshold, tilt, bits, whole_bits in _TESTS:
        half = _bound(d, threshold, tilt, 64)
        whole = _bound(d, threshold, tilt, 128)
        cost = root + max(2*half, whole)
        assert cost < Q(1, 2**bits)
        assert whole < Q(1, 2**whole_bits)
        print(threshold, bits, whole_bits, float(cost))


def _multiply(a, x):
    n = len(a)
    return tuple(sum(c*x[j-i]*(1 if i <= j else -1) for i, c in enumerate(a)) % 16
                 for j in range(n))


def _small():
    arrays = list(product(range(16), repeat=2))
    packed = [((x+y) % 16, (y-x) % 16) for x, y in arrays]
    masks = list(product((-1, 0, 1), repeat=2))
    for a in masks:
        for b in masks:
            if a == b:
                continue
            c = tuple(x-y for x, y in zip(a, b, strict=True))
            step = 4 if any(t % 2 for t in c) else 8
            counts = dict.fromkeys(arrays, 0)
            for x in packed:
                counts[_multiply(c, x)] += 1
            for (x, y), v in counts.items():
                assert counts[(x+step) % 16, y] == counts[x, (y+step) % 16] == v
    print("checked all 72 ordered pairs and 256 inputs in degree two")


if __name__ == "__main__":
    _small()
    _audit()
