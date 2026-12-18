from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from defect.bounds import Q, TRANSFER, linear_step, tail


def cost(m, k, p, bands=8, opening=None, opening_cost=511, extra=0):
    assert 0 <= p <= k <= bands <= 8
    gain = p*511+(k-p)*256+extra
    short = p*511+(k-p)*192
    if opening is not None:
        assert 0 <= opening <= 255
        gain += 256+opening
        short += 192+min(opening, 192)
    assert opening_cost in (0, 448, 511)
    unpaired = m*1024+bands*511+opening_cost-gain
    paired = (unpaired+gain-short)//2
    first = F(Q**128 * 16**unpaired, Q**2048)
    second = F(2 * Q**64 * 256**paired, Q**2048)
    return gain, short, unpaired, paired, first+second


def report():
    assert Q == 2**32-99
    assert 8*F(18, 25)**256 < F(1, 2**118)
    assert 8*F(59, 100)**256 < F(1, 2**191)
    print("chunk rank loss under 2^-118 for all listed patterns and 2^-191 for signed")
    for m, k, p, bits in [(10, 0, 0, 2083), (12, 8, 1, 3103), (12, 7, 1, 2079),
                          (12, 6, 1, 1055), (12, 7, 0, 1059), (12, 4, 3, 1047)]:
        *dims, risk = cost(m, k, p)
        assert risk < F(1, 2**bits)
        print("m,k,p", m, k, p, "gain short full paired", *dims, "under 2^-"+str(bits))
    for k, d, bits in [(5, 0, 1055), (4, 32, 159), (4, 64, 287), (4, 192, 799)]:
        *dims, risk = cost(12, k, 1, opening=d)
        assert risk < F(1, 2**bits)
        print("weights", k, "opening degree", d, "gain short full paired", *dims, "under 2^-"+str(bits))
    for k, d, budget, bits in [(5, None, 448, 283), (4, 0, 448, 283), (4, None, 0, 1051)]:
        *dims, risk = cost(12, k, 1, opening=d, opening_cost=budget)
        assert risk < F(1, 2**bits)
        print("scalar weights", k, "opening budget", budget, "gain short full paired", *dims,
              "under 2^-"+str(bits))
    assert cost(12, 3, 1, opening_cost=0)[-1] > F(1, 2**29)
    assert cost(12, 4, 1, opening_cost=448)[-1] > 1
    assert cost(12, 4, 1, opening=0)[-1] > F(1, 2**33)
    assert cost(12, 5, 1)[-1] > F(1, 2**33)
    assert cost(14, 8, 1)[-1] > 1
    assert cost(12, 0, 0)[-1] > 1
    print("unremoved, three-weight, insufficient opening and extra-column controls exceed the target")
    one = linear_step(1, 8)
    assert one < F(1, 2**191)
    assert 8*max(linear_step(p, 8) for p in (1, 2, 3)) < F(1, 2**124)
    rank = 8*F(18, 25)**256
    moment = tail(10, 427000, 207, 95)
    exceptional = rank+F(1, 2**124)+F(1, 2**128)+10*F(1, 2**159)
    assert exceptional < F(1, 2**118)
    risk = TRANSFER*(moment+exceptional)
    assert risk < F(1, 2**94)
    assert 5531000+427000 == 5958000
    assert F(1, 2**90)+risk < F(1, 2**89)
    print("combined exceptions under 2^-118, joint block 15 tail under 2^-94, 136-image tail under 2^-89")


if __name__ == "__main__":
    report()
