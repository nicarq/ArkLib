"""Combine the six input tests and the image estimate on the original measure."""
from fractions import Fraction as F
from math import ceil
from columns import PLANS, RANK, SCALE, WEIGHT, ceiling_at, test
from images import numerator, CENTER


def report():
    prefix = RANK
    print("center minimum_pass maximum_selection moment_bits")
    for r,v,u in PLANS:
        floor = F(u,1000)
        _, _, _, edge, bits, *_ = test(r,v,floor)
        assert edge+2064*ceiling_at(r) == WEIGHT*SCALE*(1-floor)
        prefix += F(1,2**bits)
        print(r,floor,1/floor,bits)
    assert prefix < F(1,2**32)
    miss = F(49,50)**4096
    image = numerator(88)/(1030000-CENTER)**88
    assert image < F(1,2**64)
    assert miss < F(1,2**119)
    assert prefix+miss+image < F(1,2**32)
    assert min(u for r,v,u in PLANS)==20
    assert 25033103-1030000 == 24003103
    print("rank plus six moment bounds, retries and images together below 2^-32")
    print("maximum residual energy",25033103-1030000)
    target = F(1,100)
    free = target-F(646,10**6)-F(1,2**32)-F(4,1000)
    print("illustrative raw mass ceilings per billion for one tier, exterior loss 0.004")
    for r,v,u in PLANS:
        cap = free*u*10**6
        print(r,int(cap))
    overall = F(4,1000)+F(1,2**32)+F(50,10000)+F(646,10**6)
    assert overall<F(9647,10**6)
    print("illustrative loss, ppm rounded up",ceil(overall*10**6))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    report()
