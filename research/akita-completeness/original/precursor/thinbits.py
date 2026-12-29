from functools import cache
from math import comb, isqrt, log2

from law import F, Q

assert __debug__
UNIT = 2**1152


def root(n, d):
    if d == 2:
        return isqrt(n) + 1
    if d == 4:
        return isqrt(isqrt(n)) + 1
    assert d == 3 and n > 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        t = (2 * x + n // (x * x)) // 3
        if t >= x:
            assert x**3 <= n < (x + 1) ** 3
            return x + 1
        x = t


def split(x, i):
    return tuple(tuple(v for j, v in enumerate(x) if j >> i & 1 == a) for a in (0, 1))


@cache
def moment(x, k=1, a=1):
    if not any(x):
        return UNIT
    if len(x) == 1:
        return 1 + (UNIT * comb(2 * a, a) ** (4 * k) >> (8 * a * k))
    upper = UNIT
    for i in range(len(x).bit_length() - 1):
        p, q = split(x, i)
        if not any(p) or not any(q):
            return moment(p if any(p) else q, k, a)
        base = root(moment(p, 2 * k, a) * moment(q, 2 * k, a), 2)
        if k in (2, 3):
            for u, v in ((p, q), (q, p)):
                base = min(
                    base,
                    root(moment(u, k + 1, a) ** k * moment(v, k * (k + 1), a), k + 1),
                )
        if k > 1:
            tail = min(
                moment(p, k - 1, a),
                moment(q, k - 1, a),
                root(moment(p, k - 1, 2 * a) * moment(q, k - 1, 2 * a), 2),
            )
            if k == 2:
                tail = min(tail, moment(p, 1, 2 * a), moment(q, 1, 2 * a))
            base += (comb(k, 2) * tail + 2**127 - 1) >> 127
        upper = min(upper, base)
    return upper


def score(pat):
    return F((Q - 1) * moment(pat), UNIT) * F(Q - 1, Q - 2) ** 8


def check():
    assert F(Q, (Q - 1) ** 2) <= F(1, 2**127)
    assert Q > 2**127
    pat = tuple(int(i < 52 or 116 <= i < 148) for i in range(256))
    assert sum(pat) == 84
    reg = score(pat)
    low = max(score(p) for p in split(pat, 0))
    print("last-row point bounds", -log2(reg), -log2(low))
    assert reg < F(1, 2**170)
    assert low < F(1, 2**38)


if __name__ == "__main__":
    check()
