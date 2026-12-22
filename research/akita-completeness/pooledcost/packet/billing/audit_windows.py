from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod

from multi import SCALE
from quartic import patterns

assert __debug__
rates = [509] * 121 + [535] * 2 + [620] * 3 + [800, 1000]
cos = (1, 0, -1, 0)


def table(word, t, s):
    a = Q(1)
    for g in range(-t, 16 - t):
        r = rates[(s - g) % 128]
        taps = [v for z in word for u, v in z if 0 <= g + u < 16]
        b = sum(
            (1000 + r + (1000 - r) * cos[sum(b * v for b, v in zip(bits, taps)) % 4])
            ** 2
            for bits in product((0, 1), repeat=len(taps))
        )
        a *= Q(b, 4000000 * 2 ** len(taps))
    return a


@cache
def direct(word, t):
    patterns = Counter()
    for bits in range(65536):
        row = tuple(
            cos[
                sum(c for a, c in word[0] if 0 <= g + a < 16 and (bits >> (g + a)) & 1)
                % 4
            ]
            for g in range(-t, 16 - t)
        )
        patterns[row] += 1
    return patterns


def value(word, t, s):
    p = direct(word, t)
    r = [rates[(s - g) % 128] for g in range(-t, 16 - t)]
    return Q(
        sum(
            w
            * prod((1000 + v + (1000 - v) * c) ** 2 for v, c in zip(r, a, strict=True))
            for a, w in p.items()
        ),
        65536 * 4000000**16,
    )


def main():
    words = sorted(set(patterns(1)) | set(patterns(2)))
    independent = full = 0
    with open("windows.out") as f:
        for j, w in enumerate(words):
            if not w:
                continue
            times = [a for taps in w for a, v in taps]
            for z in min(times), max(times):
                i, t, *col = map(int, next(f).split())
                assert i == j and t == z
                if all(len(taps) == 1 for taps in w):
                    for s, c in enumerate(col):
                        x = SCALE * table(w, t, s * 8)
                        assert x <= c <= x + 23
                        independent += 1
                elif len(w) == 1 and full < 6:
                    for s in (0, 1, 4, 15):
                        x = SCALE * value(w, t, s * 8)
                        assert x <= col[s] <= x + 23 * 256
                    full += 1
        assert not f.read() and full == 6
    print("quadratic windows", independent, "direct one-lane evaluations", 4 * full)


if __name__ == "__main__":
    main()
