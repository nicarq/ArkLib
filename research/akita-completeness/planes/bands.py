from functools import cache
from fractions import Fraction as F
from pathlib import Path

ODD = F(2331, 2330)
EVEN = F(1016, 1015)
BASE = F(1066, 1000)


@cache
def prefix(n):
    row = [0, 1]
    value = 1
    for i in range(1, n+1):
        value = value*(n+1-i)//i
        row.append(row[-1]+value)
    assert row[-1] == 1 << n
    return row


@cache
def central(a, b):
    x, y = prefix(a), prefix(b)
    total = 0
    for j in range(b+1):
        midpoint = (a+2*b+1)//2-2*j
        lo = min(a+1, max(0, midpoint-16))
        hi = min(a+1, max(0, midpoint+16))
        total += (x[hi]-x[lo])*(y[j+1]-y[j])
    return total


def powers(r):
    return [(r.numerator**n, r.denominator**n) for n in range(1025)]


def cover():
    x, y = powers(ODD), powers(EVEN)
    pending = [(0, 0, 1024, 1024)]
    while pending:
        a, b, c, d = pending.pop()
        if a+b > 1024:
            continue
        c, d = min(c, 1024-b), min(d, 1024-a)
        mass = central(a, b)
        if mass*x[c][0]*y[d][0]*BASE.denominator <= (
                x[c][1]*y[d][1]*BASE.numerator << (a+b)):
            yield a, b, c, d, mass
            continue
        assert a < c or b < d, (a, b, c, d)
        if c-a > 2*(d-b):
            t = (a+c)//2
            pending.extend([(t+1, b, c, d), (a, b, t, d)])
        else:
            t = (b+d)//2
            pending.extend([(a, t+1, c, d), (a, b, c, t)])


def fits(n, bits):
    return ((BASE.numerator**64 * ODD.denominator**(31*n) *
             EVEN.denominator**(10*n)) << bits) < (
        BASE.denominator**64 * ODD.numerator**(31*n) * EVEN.numerator**(10*n))


if __name__ == "__main__":
    assert 1 < ODD < EVEN
    with Path("boxes.tsv").open("w") as out:
        print("odd_low even_low odd_high even_high central_count".replace(" ", "\t"), file=out)
        for count, row in enumerate(cover(), 1):
            print(*row, sep="\t", file=out)
    print("rectangles", count)
    for bits in (22, 26, 28):
        lo, n = 0, 1024
        while lo+1 < n:
            t = (lo+n)//2
            if fits(t, bits):
                n = t
            else:
                lo = t
        assert fits(n, bits) and not fits(n-1, bits)
        print("two digits, monomials", n, "bits per test", bits)
