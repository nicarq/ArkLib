from fractions import Fraction as F
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd().parents[1] / "general"))
import allowance as grid

ref = grid.ref
PPB = 10**9
S = 512 * PPB
M = 509_958_579_976
ALPHA = F(3, 5)
BETA0 = F(37, 25000)
EARLY = F(1_003_291, 10**6)
GAMMA = F(200, 199)
BETA = GAMMA * BETA0
GAP = S - ALPHA*M
P = BETA*M/GAP
C = BETA*S/(ALPHA*GAP)
H = ALPHA/GAP
T = 1 - GAP/(100*S)


def base(first, second):
    return P + C*(first + F(4, 3)*second)


def quote(group, weight, placement):
    scale = H/weight
    if group.kind != "residual":
        z = ref.group(group.kind, placement)
        return base(scale*z[1], scale**2*z[2]) + F(5, 2)*scale**8*z[8]
    band, = placement
    v, u, loss = grid.moments(band, grid.normalized_moments())
    scale /= 1000
    square = grid.mean(grid.SQUARE, [a*scale**i for i, a in enumerate(u)])
    price = base(v[1]*scale, v[2]*scale**2) + F(9, 5)*square + 7*scale*loss
    assert price >= P + F(9, 5)*grid.SQUARE[0]
    return price


def report():
    assert ref.inventory() == M and S == ref.SCALE
    assert (ALPHA, BETA0, GAMMA) == (ref.prior.ALPHA, ref.prior.BETA, ref.prior.TRANSFER)
    assert 1/((1-F(32792826, 10**10))*(1-F(15, 10**10))) <= EARLY < grid.TRANSFER
    assert F(36, 10000) <= P <= ref.P and 0 < C <= F(62, 10000)
    assert C/5 <= P and C <= ref.C and 0 < H <= ref.H
    known = residual = cube = 0
    for group, weight in ref.weights().items():
        cost = weight*max(quote(group, weight, choice) for choice in group.options)
        if group.kind == "residual":
            residual += cost
            if 23 <= group.block <= 28:
                spectral = max(grid.norm(i, weight) for i, in group.options)
                assert spectral < 2**94
                cube += weight*spectral*10*(F(2, 2**131)+F(7, 2**124))
        else:
            known += cost
    reference = T**4096 + F(1, 2**76) + F(1, 2**159) + EARLY*(
        ref.prior.DENSITY*known + grid.DENSITY*residual)
    assert EARLY*(10*2**94*F(20,2**194)+F(1,2**2013)+F(1,2**7500)+F(1,2**162)) < F(1,2**91)
    print("without cube tests ppb", ceil(PPB*reference))
    print("cube frequency charge ppb", ceil(PPB*EARLY*cube))
    reference += EARLY*cube + F(1,2**91)
    rounded = ceil(PPB*reference)
    margin = 4_000_000-rounded
    coefficient = 5*EARLY*GAMMA*S/GAP
    sufficient = margin//coefficient
    print("inventory", M, "gap", GAP, "retry cutoff", T)
    print("retry ppb", ceil(PPB*T**4096))
    print("known groups ppb", ceil(PPB*EARLY*ref.prior.DENSITY*known))
    print("residual images ppb", ceil(PPB*EARLY*grid.DENSITY*residual))
    print("joint reference ppb", rounded, "remaining ppb", margin)
    print("pooled raw coefficient", coefficient, "sufficient ppb", sufficient)
    assert (rounded, sufficient) == (3_899_691, 8006)
    assert rounded + coefficient*sufficient < 4_000_000


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
