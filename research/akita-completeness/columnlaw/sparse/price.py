"""Exact integer one-column debit of directl3/marginal.md, buffered, with a free remainder cap.

A column has centre s (an upper bound for the fixed part of its energy), a
remainder R with |R| <= cap and E R^2 <= V, and a fluctuation Z >= 0 with
E Z^4 <= W^4, such that E_j <= s + |R| + Z on a pass. For any k > 0 and any
buffer, marginal.md and columnlaw/README.md give the bound
    E (C(E_j)/U - a)_+ <= fixed - a + rate * (U V + k W^4)
with fixed = max(a, C(e + 50(steps+1))) and rate the largest ratio of the
price excess over the penalty min_{0<=z<=min(g,cap)} U z^2 + k (g-z)^4 at the
gaps g = 50 i, i > steps, where e is s rounded up to a multiple of 50.
All arithmetic is integer; ratios are compared by cross multiplication and the
final product is rounded up.
"""
from functools import cache, lru_cache
from pathlib import Path
from hashlib import sha256

UNIT = 10**9
N = 512
LEVELS_PATH = Path(__file__).resolve().parent / "levels.txt"
PRICE_DIGEST = "c1e0a437cce851c1510ad1392ef4205f3b05ada984292d7d139f06e6d127d071"
KS = tuple(range(1, 21))+(22, 25, 28, 32, 40, 50, 64, 100)
STEPS = (0, 5, 10, 15, 20, 30, 40, 50, 60, 80, 100, 120, 160, 200)


def read_levels():
    raw = LEVELS_PATH.read_bytes()
    assert sha256(raw).hexdigest() == PRICE_DIGEST
    points = [tuple(map(int, t.split())) for t in raw.decode().splitlines()]
    assert all(e == 50*i for i, (e, _) in enumerate(points))
    price = [c for _, c in points]
    assert price[0] == 0 and price[-1] == N*UNIT and price == sorted(price)
    return price


LEVELS = read_levels()
TOP = 50*(len(LEVELS)-1)


def allowance(j):
    return (120, 56, 50, 49)[(j >= 80)+(j >= 240)+(j >= 272)]*10**7


def penalty(k, g, cap):
    """A lower bound on min_{0<=z<=min(g,cap)} U z^2 + k (g-z)^4 (directl3/direct.py)."""
    a, b = 0, min(g, cap)

    def deriv(z):
        return UNIT*z-2*k*(g-z)**3
    if deriv(b) <= 0:
        a = b
    else:
        while b-a > 1:
            t = (a+b)//2
            if deriv(t) <= 0:
                a = t
            else:
                b = t
    return UNIT*a*a+k*(g-b)**4


@cache
def grid(k, cap):
    return tuple(penalty(k, 50*i, cap) for i in range(len(LEVELS)+1))


@cache
def line(e, base, k, steps, cap):
    """(fixed - base, num, den): excess <= fixed-base + (num/den) * penalty on every gap."""
    g = grid(k, cap)
    start = e//50+1
    if start+steps >= len(LEVELS):
        return LEVELS[-1]-base if LEVELS[-1] > base else 0, 0, 1
    fixed = max(LEVELS[start+steps], base)
    num, den = 0, 1
    for i in range(steps+1, len(LEVELS)-start):
        value = LEVELS[start+i]-fixed
        if value > 0 and value*den > num*g[i]:
            num, den = value, g[i]
    return fixed-base, num, den


def debit(s, base, width, variance, cap):
    """Integer upper bound, in units of 1e-9 price units, on E (C(E_j)/U - a)_+."""
    assert width >= 0 and variance >= 0 and cap >= 0
    e = max(0, 50*(-(-s//50)))
    if e >= TOP:
        return N*UNIT-base
    return rounded_debit(e, base, width, variance, cap)


@lru_cache(maxsize=65536)
def rounded_debit(e, base, width, variance, cap):
    """Equal fixed prices skip only nonpositive excesses. Later prices cannot decrease."""
    best = N*UNIT-base
    last = -1
    for steps in STEPS:
        index = e//50+1+steps
        if index >= len(LEVELS):
            break
        fixed = max(0, LEVELS[index]-base)
        if fixed >= best:
            break
        if fixed == last:
            continue
        last = fixed
        for k in KS:
            _, num, den = line(e, base, k, steps, cap)
            d = fixed+(num*(UNIT*variance+k*width**4)+den-1)//den
            best = min(best, d)
    return max(best, 0)


def ppm(total):
    return total/(N*UNIT)*1e6
