from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

from phase_cost import FIELD, FIXED, GOOD, Q
from rowbounds import upper_root
from window_rank import lower

N = 4096
R = 1507
CAPS = (800, 1100, 1400, 1700, 1900, 2048, 2150, 2250, 2350, 2400, 2450)
THRESHOLD = 10**18


def moment(c):
    d = ceil(c - F(3 * c**2, 5 * N))
    a, b = 1, 0
    for j in range(2, 9):
        a, b = b, 2 * (j - 1) * (d * a + b)
    return F(2**32, Q) ** 512 * F(b, c**8)


@cache
def loss(cap):
    s = lower(N, N, 1, cap)
    assert cap < s < N
    assert Q ** (2 * (s - cap)) > (64 * s) ** s
    c = N - s
    d = upper_root(F(c) - F(c * c, N))
    norm = 1 + F(N * R, c) * (1 + d)
    common = N + N * R * (1 + N // 2)
    average = moment(c)
    regular = GOOD * norm**8
    bad = F(6, FIELD) * FIXED * F(common, c) ** 8
    return s, c, average, regular, bad


def main():
    log = Path(__file__).with_name("linear.log").read_text()
    assert log.splitlines()[-1] == f"mean square normalized bound {R}"
    assert sum(j**4 for j in [1, 2, 4, 8]) * 5 >= 3 * 85**2
    print(
        "width, excluded minor, projection, grid, regular Fourier, fixed-frequency prices at 1e18"
    )
    for w in CAPS:
        s, c, *prices = loss(w)
        print(w, s, c, *(ceil(t * THRESHOLD) for t in prices))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
