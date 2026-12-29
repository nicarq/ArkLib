from math import comb

import columns5
import integrate as it
import lastcells
import seedpower
import thinbits
from law import F, Q, rr
from projective import root
from rare5 import tailfn
from root64 import base, fee, prefix

assert __debug__
CAP = 224 * 1024
EDGE = 200000
DISPLACEMENT = 768000


def energy():
    row_low = F(27487, 16) + 4
    assert 224 * (5124 - row_low) <= DISPLACEMENT
    tail = tailfn(8)
    last = charge = F(0)
    for x in range(1534000, 3400000, 2000):
        price = seedpower.point_price(x + 2000 + DISPLACEMENT)
        assert last <= price <= 1
        charge += (price - last) * tail(x) if last else price
        last = price
        if price == 1:
            break
    assert last == 1
    extra = F(14 * 2**133, Q) * charge
    print("face energy", float(extra))
    assert extra < F(1, 100)


def faces():
    assert columns5.L == 2**129
    assert rr ** (128 * 24) * 4096 < 4100
    delta = 2 * columns5.singular_count(1, 1) + F(20, columns5.L)
    price = 4100 * (delta + root(F(comb(15, 12), 16 ** (4 * 12)), 3))
    assert 64 * price + F(64 * 2, Q) < F(1, 2**39)
    inc = rr ** (128 * 96) * (base + 3 * prefix) + rr**256 * (
        4 * fee(63, 241, 4) + fee(127, 784, 2)
    )
    assert inc * 2**155 < 1


def ranges(bound):
    def on_face(x, bad):
        return max(bound(f, x, bad, CAP) for f in (it.faces.BROAD, it.faces.EARLY))

    high = min(1, 12 * lastcells.sc.outside(32, double=True)(EDGE) + F(1, 2**48))
    total = F(0)
    for i in range(4):
        price = on_face(EDGE, i) + high * on_face(CAP, i)
        total += 225 * comb(3, i) * F(it.mass(-15 * i * it.N) * price, it.Q**2)
    extra = F(14 * 2**133, Q) * total
    print("face range", float(extra))
    assert extra < F(2, 100)


def check(bound):
    thinbits.check()
    faces()
    energy()
    ranges(bound)

    assert (
        F(764 + 10 + 20, 1000) * (1 + F(3, 2**24))
        + F(14 * 2**133, Q * 2**39)
        + F(1, 2**22)
    ) < F(795, 1000)
