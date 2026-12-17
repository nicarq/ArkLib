from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path

from addresses import TRANSFER, loss, tail

PROFILES = ((17, 21), (152, 80))
COSSETS = ((98, 21), (722, 80), (1024, 90))
ARBITRARY = ((715, 21), (870, 32))


def four_levels(s):
    return sum(sorted((comb(s, i) for i in range(s+1)), reverse=True)[:4])


def slope(n, b):
    j = 41*n-3*64
    return all((four_levels(s)**j << (b*(s-3))) <= (1 << (s*j)) for s in range(4, n+1))


def repeated(n, b):
    assert n%2 == 0
    return (comb(n, n//2)**41 << (2*64+b)) < 1 << (41*n)


def packs(t, d, b):
    assert t%2 == 0 and t <= 1024 and d >= 1
    return ((4*comb(t, t//2))**d << b) <= (1 << (t*d))


def costs(n, b):
    t = 2
    fees = {}
    for d in range(2048, 0, -1):
        while t < n and not packs(t, d, b):
            t += 2
        fees[d] = min(t, n)
    return fees


def verify_fees(n, b, fees):
    assert set(fees) == set(range(1, 2049))
    previous = n
    for d in range(1, 2049):
        t = fees[d]
        assert t <= previous
        if t < n:
            assert packs(t, d, b)
        if t >= 4:
            assert not packs(t-2 if t%2 == 0 else t-1, d, b)
        previous = t
    cap = 0
    d = 2048
    for t, length in sorted(Counter(fees.values()).items()):
        assert fees[d] == fees[d-length+1] == t
        if t < n:
            assert packs(t, d-length+1, b)
        cap += length*t
        d -= length
    assert d == 0 and cap == sum(fees.values()) < 41*n
    return cap


def plan(n, b):
    fees = costs(n, b)
    cap = verify_fees(n, b, fees)
    assert sum(costs(n-1, b).values()) >= 41*(n-1)
    assert 2048*1024*128 < 2**32-99
    print("arbitrary polynomial rows", n, "bits", b, "budget", cap, "directions", 41*n)
    if n == 715:
        assert cap == 29314
        lines = ["first_rank\tlast_rank\tcost"]
        lo = 1
        for t, size in sorted(Counter(fees.values()).items(), reverse=True):
            lines.append(f"{lo}\t{lo+size-1}\t{t}")
            lo += size
        Path("ranks.tsv").write_text("\n".join(lines)+"\n")


def account():
    high = loss(8, 0, 9, True)
    assert 10*high < F(1, 2**16000)
    extra = TRANSFER*(F(1, 2**21)+10*high)
    assert extra < F(482, 10**9)
    for old, fee, new in ((61, 2417060, 64), (110, 3294148, 114), (110, 2732329, 114)):
        assert F(old, 10**6)+extra+F(fee, 10**12) < F(new, 10**6)
    moment = tail(10, 427000, 207, 95)
    for b in (21, 32, 80):
        u = TRANSFER*(F(1, 2**b)+10*high+moment)+F(1, 2**90)
        assert u < F(1, 2**(b-1))
    print("extra selection cost below 482 per billion, old 64 and 114 ppm allowances suffice")


if __name__ == "__main__":
    for count, bits in PROFILES:
        assert slope(count, bits) and not slope(count-1, bits)
        print("one monomial per stride", count, "bits", bits)
    for count, bits in COSSETS:
        assert repeated(count, bits)
        if count != 1024:
            assert not repeated(count-2, bits)
        print("common nonzero stride", count, "bits", bits)
    for count, bits in ARBITRARY:
        plan(count, bits)
    account()
