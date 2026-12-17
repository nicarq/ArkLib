from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"coincident"))
from addresses import Q, tail, TRANSFER, list_risk


def linear_step(p, m):
    assert 1 <= p <= 8 and m%4 == 0
    assert p+3 <= m and (p+1)*511 < 256*m
    gap = m-p-3
    lower = F(255) if gap == 0 else F(1, Q**gap-1)
    return lower/(Q-1)**2+F(1, (Q-1)*Q**(256*m-(p+1)*511))


def carry_step(a, copies=1):
    assert 2 <= a <= 64 and copies >= 1
    fiber = (1+7//a)**10 * (1+3//a)
    alphabet = 1+7*(2*a-1) if a < 4 else 64
    ratio = Q**2*alphabet*F(fiber, Q)**(8*copies)
    assert 0 < ratio < 1
    return F(Q, (Q-1)**2)*ratio/(1-ratio)


def power_test(value, bits):
    assert value < F(1, 2**bits), bits


def head(m, boundary):
    grid = F(2**32, Q)**2048
    atom = F(5, 2**33)
    cost = 511+255*boundary
    bits = 6400*boundary
    both = (Q**(128+cost)*atom**(256*m))/2**(7*256*boundary)
    single = (2*Q**(64+cost//2)*atom**(128*m))/2**(14*128*boundary)
    return grid*2**bits*(both+single)


def report():
    assert Q == 2**32-99
    one = linear_step(1, 4)
    two = linear_step(3, 8)
    power_test(one, 56)
    power_test(two, 127)
    for p in range(1, 9):
        for m in range(4, 25, 4):
            if p+3 <= m and (p+1)*511 < 256*m:
                u = linear_step(p, m)
                assert u <= (one if m == 4 else two)
    print("one component, one product below 2^-56")
    print("two components, one through three products below 2^-127")
    for a, bits in [(2, 51), (3, 84), (4, 137), (8, 217)]:
        value = carry_step(a)
        power_test(value, bits)
        for other in range(a, 65):
            assert carry_step(other) <= value
        print("scale at least", a, "arbitrary opening list below 2^-"+str(bits))
    power_test(carry_step(2, 2), 139)
    print("doubling with two independent images below 2^-139")
    assert 4**88 > Q**5
    assert 3*8**10 < Q-1 < 4*8**10
    assert 4*Q < 15*((8**11-1)//7) < 5*Q
    assert 2*135**2 < Q
    assert 2*(511//2) <= 511 and (511+255)//2 == 383
    first = head(5, True)
    clean = head(3, False)
    raw = list_risk(1, 0, 511, 256, 0)
    power_test(first, 720)
    power_test(clean, 1571)
    power_test(raw, 2051)
    assert raw < clean < first
    print("three clean chunks below 2^-1571, boundary with two extra planes below 2^-720")
    moment = tail(10, 427000, 207, 95)
    for name, charge, b in [
        ("full image steps", two, 89),
        ("one component allowed", one, 52),
        ("scale at least four", carry_step(4)+two, 89),
        ("scale at least three", carry_step(3)+two, 80),
        ("scale at least two", carry_step(2)+two, 48),
        ("doubling with two independent images", carry_step(2, 2)+two, 89)]:
        exception = 8*charge+10*first+F(1, 2**128)
        assert TRANSFER*exception < F(1, 10**9)
        assert F(1, 2**90)+TRANSFER*(moment+exception) < F(1, 2**b)
        print(name, "joint 136-image energy tail below 2^-"+str(b))
    for old, fee, budget in [(61, 2417060, 64), (110, 3294148, 114), (110, 2732329, 114)]:
        assert F(old, 10**6)+F(fee,10**12)+F(1,10**9) < F(budget, 10**6)
    print("additional cost below one per billion, 64 and 114 ppm budgets unchanged")


if __name__ == "__main__":
    report()
