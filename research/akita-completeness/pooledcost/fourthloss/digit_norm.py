from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from pathlib import Path

from hinge import earlier
from partial_rank import FIELD, FIXED, GOOD, N, Q, R, moment, upper_root

BOUND = 25
SCALE = 10**12
CAPS = (2650, 2877)


def centered_moment():
    m = [
        F(sum((2 * i * i - 43) ** t for i in range(-8, 8)), 16 * 2**t)
        for t in range(13)
    ]
    assert N == 2**12 and m[0] == 1 and m[1] == 0
    for _ in range(12):
        m = [sum(comb(t, k) * m[k] * m[t - k] for k in range(t + 1)) for t in range(13)]
    return m[-1]


@cache
def exception():
    scale = F(2 * BOUND - 43, 2)
    grid = F(2**32, Q) ** 512 * centered_moment() / (N * scale) ** 12
    assert R == 1507 and R <= 39**2 and 85 <= 10**2
    assert F(85, 4) * (1 + R) + 5 * 39 <= 33000
    phase = (GOOD + 6 * FIXED / FIELD) * (33000 / scale) ** 12
    return earlier * (grid + phase)


@cache
def projected(cap):
    lo, hi = cap, N
    while hi > lo + 1:
        s = (lo + hi) // 2
        if Q ** (2 * (s - cap)) > (BOUND * N) ** s:
            hi = s
        else:
            lo = s
    s = hi
    assert cap < s < N and Q ** (2 * (s - cap)) > (BOUND * N) ** s
    c = N - s
    d = upper_root(F(c) - F(c * c, N))
    norm = 1 + F(N * R, c) * (1 + d)
    common = N + N * R * (1 + N // 2)
    regular = GOOD * norm**8
    bad = F(6, FIELD) * FIXED * F(common, c) ** 8
    return s, c, moment(c), regular, bad


def main():
    old = Path(__file__).parents[1] / "partials/linear.log"
    assert old.read_text().splitlines()[-1] == f"mean square normalized bound {R}"
    assert exception() <= F(22, 10**10)
    print("selected norm exclusion in trillionths", ceil(exception() * SCALE))
    print("width, minor, projection, grid, regular and fixed in 1e-18")
    for cap in CAPS:
        s, c, *terms = projected(cap)
        print(cap, s, c, *(ceil(t * 10**18) for t in terms))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
