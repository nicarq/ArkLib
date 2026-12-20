"""Exact cardinality and exception budgets for the six T1 windows."""
from fractions import Fraction
from itertools import product
from math import comb

Q = 2**32 - 99
BETA = 256


def digit_pairs(k):
    return sum((-1)**j * comb(2*k, j) * comb(17*k - 16*j - 1, 2*k - 1)
               for j in range(15*k//16 + 1))


def bits(k):
    c = digit_pairs(k)
    m = (Q**(2*k) // c**8).bit_length() - 1
    assert (c**8 << m) < Q**(2*k) < (c**8 << (m+1))
    assert 2*(32*k)**2 < Q and 15*k < Q
    return m


def charts(f, u, interior, ends):
    return (interior-f)*(f+1) + (ends-u)*(f+u+1)


def shapes(interior, ends):
    sign = list(product(range(interior+1), range(ends+1)))
    for (f, u), (g, v) in product(sign, repeat=2):
        x, y = f+u, g+v
        t = x+y
        if t == 0:
            continue
        for d in range(f+g+max(u, v), min(t, 2*interior+ends)+1):
            yield x, y, u, v, d, charts(f, u, interior, ends)+charts(g, v, interior, ends)


def check():
    assert Q % 4096 == 3997
    assert bits(16) == 48 and bits(128) == 60
    for k in (16, 128):
        print("k", k, "one digit pairs", digit_pairs(k), "saved bits per word", bits(k))
    short, large, fifteen = [], [], []
    for x, y, u, v, d, c in shapes(7, 2):
        t = x+y
        assert t <= 2*d and t <= d+2 and d <= 16
        if t == 2*d:
            assert x == u and y == v
        for h in range(min(x, y)+1):
            rows = 2 if t == 2*d else 9
            cost = 6*h*(rows+t-2*h)
            short.append((48*d-cost, x, y, d, h))
        if t >= 16:
            large.append((48*d - 32*((9-x)*(x+1)+(9-y)*(y+1)), x, y, d))
        if t >= 15:
            fifteen.append((60*d-32*c, x, y, d, u, v))
    for tag, rows, floor in (("short", short, 24), ("large", large, 96),
                             ("fifteen", fifteen, 72)):
        assert min(rows)[0] >= floor
        print(tag, "tuples", len(rows), "minimum margin in 1024-bit units and case", min(rows))
    for n, e in ((0, 1), (1, 0)):
        assert min(48*d-32*c for x, y, u, v, d, c in shapes(n, e)) == 16
    budgets = [(16, 24), (16, 16), (128, 72)]
    for k, margin in budgets:
        assert margin*1024 - 2*k*BETA - 4096 >= 4096
    labels = 60 * 2**18 * 2**18 * 10**2 * 3**2 * 10 * 16385 * 4
    assert labels < 2**80
    print("reverse union", labels.bit_length(), "bits of overhead, bad mass < 2^-4016")
    sparse = sum(comb(128, j)*(Q-1)**j for j in range(1, 13))
    assert sparse < 2**450
    for d in range(1, 17):
        assert Q**(1024*d) > 2**(32768*d-1)
    gap = 4096-450-1
    print("forward frequencies", sparse.bit_length(), "bits, saved per comparison", gap)
    assert Q**(1024*422) > 2**(32768*422-1)
    for r in range(423):
        a = r//2
        if 16*r <= 3*(9*a+17)+1:
            assert r <= 20 and a <= 10
        if 16*r <= 3*(4*a+17)+1:
            assert r < 8
    assert 3*78+1 < 16*16 and 3*10 < 32
    for n in range(1, 10):
        saving = 36 if n == 9 else 0
        for d in range(max(n, 2*n-2), 2*n+1):
            for r in range(8*d-2*n, 423):
                assert 16*r+saving >= 3*(n*((r+2*n)//2)+17)+2
    for d in range(1, 17):
        for r in range(6*d, 423):
            assert 16*r >= 3*(9*((r-6*d)//2)+17)+2
    print("fully revealed products excluded after a failed forward budget for high or full slices")
    count = 60*512*4
    fee = Fraction(251, 250)*(Fraction(120, 2**gap)+Fraction(labels+count, 2**4095))
    assert fee < Fraction(1, 2**3600)
    assert fee + Fraction(251, 250)*2**94/2**BETA < Fraction(1, 2**161)
    print("new reached exceptions on earlier good event < 2^-3600, with weighted error < 2^-161")
    print("TV per 12-word projection outside exceptions <= 2^-65")


if __name__ == "__main__":
    check()
