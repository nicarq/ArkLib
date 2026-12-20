"""Price response and image energies together before crediting the 140 covered images."""
from math import ceil

from support import KS, LEVELS, N, T, TOP, UNIT, frontier, rows
from mixture import F, H, PPB, boundaries, prior, weights
from prefixes import envelope, residual
from pack import read

ALPHA = prior.ALPHA*25000
BETA = prior.BETA*25000
assert (ALPHA, BETA) == (15000, 37)
assert N == 512 and T == F(623, 625) and UNIT == 10**9


def ratio(points, moment):
    assert moment > 0
    def value(i):
        x, y = points[i]
        return 25000*y*moment, 15000*moment+37*x
    lo, hi = 0, len(points)-1
    while lo < hi:
        mid = (lo+hi)//2
        a, b = value(mid)
        c, d = value(mid+1)
        if a*d >= b*c:
            hi = mid
        else:
            lo = mid+1
    num, den = value(lo)
    answer = -(-num//den)
    for j in range(max(0, lo-1), min(len(points), lo+2)):
        a, b = value(j)
        assert num*b >= den*a
    return answer


def charge(centre, width, variance, cap):
    assert min(width, variance) >= 0
    index = max(0, -(-centre//50))+1
    if 50*index >= TOP or variance == width == 0:
        return -(-5*LEVELS[min(index, len(LEVELS)-1)]//3)
    return min(ratio(frontier(index, k, cap), UNIT*variance+k*width**4) for k in KS[cap])


def report():
    fixed, _ = boundaries()
    share = sum(w for g, w in weights().items() if g.kind == "residual")
    ok = set()
    data = read()
    print("history, total joint price, total individual image price, worst residual, ppb, below budget")
    for name, cells in sorted(data.items()):
        independent = sum(prior.rates(prior.t.position(i))[x] for i, x in enumerate(cells))
        total = sum(rows(name, charge))
        if name == "zero_s0":
            assert not any(cells)
            total = 0
        remaining = residual(cells)[1]+total-independent
        score = min(1, share*envelope(H*remaining/share))
        fits = fixed+score < F(1, 250)
        if fits:
            ok.add(name)
        print(name, total, independent, remaining, ceil(PPB*score), int(fits), flush=True)
    print("matched including the zero root", len(ok), "misses", *sorted(data.keys()-ok))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
