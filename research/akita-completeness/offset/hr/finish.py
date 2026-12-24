#!/usr/bin/env python3
"""Assemble the proved values of pi_3, pi_4 and pi_5 at C* (hr.md Sections 4 to 7).

Reads l3.log and l5.log written by annealed.c. Everything is exact rational arithmetic with upward
enclosures of exp, cosh and sqrt (budget.exp_enc, budget.cosh_hi, budget.sqrt_hi); the C outputs are
hex floats that already bound their rationals from above. The final comparisons are printed as
decimals rounded up on a 1e-6 grid.

Usage: python3 -I finish.py > finish.log
"""
import math
import re
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "budget"))
import budget as b  # noqa: E402

CAP_L4 = 791546721
BASE_L4 = 776026197
DENS7 = F(25, 12) ** 7
TARGET = F(978572, 10**6)  # 2^(-128/4096) = 0.9785720620... rounded down
MU4 = {"free": 29430734, "same": 23553290}
P_CSTAR = {"free": F(390794420, 10**9), "same": F(26203, 10**5)}


def up6(x):
    return math.ceil(F(x) * 10**6) / 10**6


def read_logs():
    l3 = (HERE / "l3.log").read_text()
    l5 = (HERE / "l5.log").read_text()
    pi3 = F(re.search(r"PROVED pi_3 <= ([\d.]+)", l3).group(1)) + F(1, 10**6)
    ks = [(F(float.fromhex(h)), F(float.fromhex(k))) for h, k in re.findall(r"^K (\S+) (\S+)$", l5, re.M)]
    even = F(float.fromhex(re.search(r"^EVEN (\S+)$", l5, re.M).group(1)))
    return pi3, ks, even


def make_B(ks):
    """B(E): bound on the odd-position failure probability of one position with top energy E."""
    rows = []
    for h, k in ks:
        kappa = b.mant((b.cosh_hi(64 * h) - 1) / 4096, 192, True)
        rows.append((h, b.mant(128 * DENS7 * k, 192, True), b.mant(F(31, 128) * kappa, 192, True)))

    def B(E):
        best = F(1)
        for h, pre, c in rows:
            v = pre * b.exp_hi(b.mant(c * E, 192, True))
            if v < best:
                best = v
        return best

    return B


def phi(Z):
    """Largest top energy of one odd S_5 position whose four z_4 elements have energy Z."""
    s = b.sqrt_hi(2 * F(Z)) / 64 + b.sqrt_hi(896)
    return s * s


def odd_worst(B, cap, n=160):
    """sup of sum_p G(Z_p) over Z_p >= 0 with sum Z_p <= cap, G = B o phi nondecreasing (64 positions).
    Positions with Z_p <= Z_1 give at most 64 G(Z_1); the others at most cap * max_i G(Z_{i+1}) / Z_i."""
    z1 = cap / 10**5
    grid = sorted({F(int(z1 * (cap / z1) ** (i / n))) for i in range(n)} | {F(cap)})
    G = [B(phi(z)) for z in grid]
    ratio = max(G[i + 1] / grid[i] for i in range(len(grid) - 1))
    return 64 * G[0] + cap * ratio, G[-1], G[0]


def main():
    pi3, ks, even = read_logs()
    B = make_B(ks)
    odd, g_cap, g_small = odd_worst(B, CAP_L4)
    pi5 = even + odd
    print("## pi_3 (annealed.c l3, Lemma 3.6)")
    print(f"pi_3 <= {up6(pi3):.6f}")
    print("## pi_5 (annealed.c l5 and the cap argument, Lemma 4.3)")
    print(f"even positions <= {up6(even):.6f}")
    print(f"odd positions: one position holding all of cap_L4: B(phi(cap)) = {float(g_cap):.6e}; tiny position: {float(g_small):.3e}")
    print(f"odd positions <= {up6(odd):.6f}")
    print(f"pi_5 <= {up6(pi5):.6f}")
    print("## pi_4: one-attempt Markov bound 31 mu_4 / cap_L4 (Section 5)")
    for model, mu in MU4.items():
        mk = F(31 * mu, CAP_L4)
        allow = TARGET - P_CSTAR[model]
        need = allow - pi3 - pi5
        print(f"{model}: Markov pi_4 <= {up6(mk):.6f}; allowance {float(allow):.5f}; room left for pi_4 after pi_3 + pi_5: {float(need):.6f}; "
              f"Markov {'closes' if mk <= need else 'does not close'}")
        print(f"   cap/31 = {CAP_L4 / 31:,.0f} against the mean bound mu_4 = {mu:,}")
    print("## Levers (Section 7)")
    for model, mu in MU4.items():
        for n_root, tgt in ((4096, TARGET), (65536, F(998646, 10**6))):
            room = tgt - P_CSTAR[model] - pi3 - pi5
            need_cap = F(31 * mu) / room if room > 0 else None
            mult = float(need_cap / BASE_L4) if need_cap else float("inf")
            print(f"{model}, {n_root} root phases: room for pi_4 {float(room):.4f}; Markov needs cap_L4 >= {float(need_cap):,.0f} (x{mult:.2f} of the base cap)")
    print("odd-position cap argument at raised L4 caps (same layout, same S_5 shape; the planner replans instead):")
    for m in (F(102, 100), F(3, 2), F(2), F(5, 2), F(3)):
        cap = int(m * BASE_L4)
        o, gc, _ = odd_worst(B, cap, n=80)
        print(f"   x{float(m):.2f}: cap {cap:,}: odd-position bound {float(min(o, 64)):.6f} (B at one full position {float(gc):.3e})")


if __name__ == "__main__":
    main()
