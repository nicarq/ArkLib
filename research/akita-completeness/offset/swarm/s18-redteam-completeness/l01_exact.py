#!/usr/bin/env python3
"""L0 and L1: exact one-coordinate tail of the extreme-magnitude input against rho_0 and rho_1.

Under L15 to L17 one response coordinate is a sum of independent fair signs times |cell| times the
mask weight. The extreme input has every cell at the largest legal magnitude, so
  L0: z = 64 (R_a + 2 R_b), R_a a sum of 1024*31 signs, R_b of 1024*10 signs, interval [-149796, 112347];
  L1: z = 4 R, R a sum of 110*31 signs, interval [-2184, 1911].
The union over coordinates bounds the failure probability of that input from above, and equals it
up to second order when the coordinates are independent. Exact rational arithmetic (big integers).
Run: python3 -I l01_exact.py > logs/l01_exact.log
"""
from fractions import Fraction as F
from math import comb, exp, log2


def tails(n):
    """T[k] = number of sign vectors of length n with sum >= n - 2k' for ... returned as cumulative counts of heads >= h."""
    c = [comb(n, h) for h in range(n + 1)]
    up = [0] * (n + 2)
    for h in range(n, -1, -1):
        up[h] = up[h + 1] + c[h]
    return c, up


def l0():
    na, nb = 1024 * 31, 1024 * 10
    ca, upa = tails(na)
    cb, _ = tails(nb)
    # z/64 = (2Ha - na) + 2(2Hb - nb). Upper failure: z > 112347 <=> z/64 >= 1756 (z/64 is even).
    # Lower failure: z < -149796 <=> z/64 <= -2342, same law by symmetry: z/64 >= 2342.
    def tail_ge(t):
        tot = 0
        for hb in range(nb + 1):
            rb = 2 * hb - nb
            need = t - 2 * rb               # Ra >= need
            ha = (need + na + 1) // 2       # smallest Ha with 2Ha - na >= need
            if ha <= 0:
                tot += cb[hb] << na
            elif ha <= na:
                tot += cb[hb] * upa[ha]
        return F(tot, 1 << (na + nb))
    up = tail_ge(1756)
    lo = tail_ge(2342)
    return up, lo


def l1():
    n = 110 * 31
    c, up = tails(n)
    def tail_ge(t):
        h = (t + n + 1) // 2
        return F(up[h], 1 << n)
    # z = 4R > 1911 <=> R >= 478 ; z < -2184 <=> R <= -547
    return tail_ge(478), tail_ge(547)


def main():
    up, lo = l0()
    coords = 2560 * 2048
    per = up + lo
    union = per * coords
    rho0 = 0.003279282523
    hoeff = coords * (exp(-112348**2 / (2 * 1024 * 71 * 64**2)) + exp(-149797**2 / (2 * 1024 * 71 * 64**2)))
    print(f"L0 extreme input (every digit of magnitude 64): one coordinate above {float(up):.6e}, below {float(lo):.6e}")
    print(f"L0 union over {coords} coordinates = {float(union):.6e}; rho_0 (proved) = {rho0:.9e}; Hoeffding recomputed {hoeff:.9e}")
    print(f"L0 ratio exact union / rho_0 = {float(union) / rho0:.4f}  (room factor {rho0 / float(union):.2f})")
    print(f"L0 with the top digit plane excluded (4 of 5 planes at magnitude 64): {float(union) * 0.8:.6e}")
    up1, lo1 = l1()
    c1 = 256 * 2048
    u1 = (up1 + lo1) * c1
    rho1 = 1.478524806e-9
    print(f"L1 extreme input (every digit of magnitude 4): one coordinate above {float(up1):.6e}, below {float(lo1):.6e}")
    print(f"L1 union over {c1} coordinates = {float(u1):.6e}; rho_1 (proved) = {rho1:.9e}; ratio {float(u1) / rho1:.4f} (room factor {rho1 / float(u1):.1f})")
    assert float(union) <= rho0 and float(u1) <= rho1
    print("no bound exceeded")


if __name__ == "__main__":
    main()
