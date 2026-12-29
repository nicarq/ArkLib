from functools import cache
from math import comb

assert __debug__


@cache
def spec(n, k):
    if k == 0:
        return (1,) + (0,) * n
    if n == 1:
        return (1, 1)
    h = n // 2
    if k <= h:
        return tuple(0 if i % 2 else spec(h, k)[i // 2] for i in range(n + 1))
    out = [0] * (n + 1)
    for w, p in enumerate(spec(h, k - h)):
        for j in range(h - w + 1):
            out[w + 2 * j] += p * (1 << w) * comb(h - w, j)
    assert sum(out) == 2**k
    return tuple(out)
