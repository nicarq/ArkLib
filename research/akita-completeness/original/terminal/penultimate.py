from math import ceil, comb

from cert4 import rate
from law import F, Q, p, rr
from listprice import BASE, design, scale
from projective import root
from rare5 import tailfn
from tail3 import bigexp

from terminal import explow

assert __debug__
cost = 4100
doublets = comb(24, 11)
big = 44 * doublets


def exposure():
    cells = range(5712, 5904)
    assert all(i // 512 == 11 for i in cells)
    assert {i % 512 for i in cells} == set(range(80, 272))
    for r in (0, 2, 3):
        for j in range(16, 80):
            assert 128 * r + j not in range(80, 272)
    for i in range(7, 11):
        assert 3312 <= 512 * i < 512 * (i + 1) <= 5712
    assert 4096 * rr ** (128 * 300) < cost
    assert Q < 2**128

    def ban(d):
        return F(Q - 1, p - 1) * 9 ** (4 * (d - 1)) / 2 ** (129 * 4)

    d = 21
    choices = F()
    for k in (1, 2, 3):
        a = 2**k
        b = 128 // a
        choices += F(a * comb(7, k), 16 ** (4 * (a - 1) * (b - 2)))
    split = cost * (ban(d) + root(Q**128 * choices**d, d))
    assert split < F(1, 2**140)
    d = 18
    span = cost * (ban(d) + root(F(2**24576, 16 ** (4 * (128 - 23) * d)), d))
    assert span < F(1, 2**120)
    assert cost * 2 * F(1, 16 ** (4 * (64 - 23))) < F(1, 2**120)
    projection = cost * 2 * doublets * F(1, 16 ** (4 * (64 - 44)))
    reg = F(2, Q * p**2) + F(10**6 + 6 * big, Q**2)
    total = (
        reg + F(7, Q) * split + F(1, 2**226) + (projection + span + F(1, 2**120)) / Q
    )
    assert total < F(1, 2**190)


def exceptions():
    failed = cost * big * 6 * F(1, 16 ** (4 * 32))
    for u in range(1, 32):
        assert 128 > 4 * u
    failed += cost * 96 * 48 * 2 * F(1, 16 ** (4 * 12))
    a = F(3 * 31, 256)
    failed += cost * 48 * 2 * (a**50 + 50 * a**49)
    high, pair, whole = map(tailfn, (4, 8, 128))

    def tail(x):
        v = 896 * F(x - 224 * 5124, 672)

        def at(fn):
            return fn(v) if v > 896 * BASE else 1

        return (big * at(whole) + 96 * at(pair) + high(x)) / Q

    return failed / Q, tail


def evaluate():
    exposure()
    failure, tail = exceptions()
    high = design(True)
    last = F(0)
    main = other = F(0)
    for x in range(2040000, 3400000, 2000):
        r = rate(x + 2000)
        y = F(scale, explow(r)) if r else F(1)
        assert last <= y <= 1
        main += F(ceil((y - last) * high(x) * 10**96), 10**96)
        other += F(ceil((y - last) * tail(x) * 10**96), 10**96)
        last = y
        if not r:
            break
    assert last == 1
    terms = [F(scale, explow(F("96.99"))), F(1, 2**142), failure, main, other]
    print(
        "penultimate in units exp(-96)", [float(t * bigexp(96) / scale) for t in terms]
    )
    assert sum(terms) * bigexp(96) < scale


if __name__ == "__main__":
    evaluate()
