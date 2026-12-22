from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

from local_words import Q, error, untranslated

GAIN = 540
B = 8**8
M = 2**32


@cache
def counts():
    cases = {}
    for row in Path("topdigits.dat").read_text().splitlines():
        w, step, c, n, interior, matches, best = map(int, row.split())
        assert w in (8, 64) and step == (8 if w == 8 else 32)
        assert (w, c) not in cases
        assert n == 4 * w * step**8
        assert 0 < matches <= interior < n
        assert 0 < matches <= best < n
        assert F(n - interior, n) == F(step * step - 1, 3 * w * step)
        cases[w, c] = F(matches, n), F(n - interior, n), F(best, n)
    assert set(cases) == {(w, c) for w in (8, 64) for c in (0, 1)}
    return cases


def estimate(a, r, h):
    if not h:
        return min(a ** (r + k - 9) + error(k) for k in range(10 - r, 10))
    w = 8**h
    partial, outside, atom = [
        max(t) for t in zip(counts()[w, 0], counts()[w, 1], strict=True)
    ]
    if r == h:
        s = M // (4 * w)
        return (atom + F(300, s)) * F(M, Q)
    loss = F(16, M) * (F(409, 1000) * B + 300)
    return (a ** (r - h) * (partial + outside) + loss) * F(M, Q)


def main():
    a = untranslated()
    assert Q == M - 99 and 6 * 409**2 > 1000**2
    for case, t in sorted(counts().items()):
        print("width, carry, interior zero, wrapped, best by signed wrap", *case, *t)
    print("rank, current bound by high pivot count in billionths, final upper")
    for r in range(1, 11):
        costs = [estimate(a, r, h) for h in range(0 if r < 10 else 1, 1 + min(2, r))]
        base = (
            min(a ** (k + r - 10) + error(k) for k in range(11 - r, 10))
            if r >= 2
            else F(1)
        )
        p = min(max(costs), base)
        assert 0 < p < 1 and p**1000 * 2 ** (GAIN * r) < 1
        print(r, *(ceil(10**9 * x) for x in costs), ceil(10**9 * p))
    assert estimate(a, 3, 2) ** 1000 * 2 ** (541 * 3) > 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
