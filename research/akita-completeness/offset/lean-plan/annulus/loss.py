"""B as a function of the one-frequency annulus ratio beta = #band / #shell.

Formulas: completeness-v2.md Sections 7.2 to 7.7; constants: its Section 8 tables.  The only
rows that read g_k are T_4ex, the selection ratio rbar_4 (inside both T_5in rows), T_5ex, T_Tin
and T_Tex.  eta = 64 beta / alpha with alpha = 12/25, g_k = (1 - 2^-79)(1 - eta)^k.
theta_5 is free in the assembly, so each line is given at the paper's theta_5 and at the best one.
Floating point: this is a sensitivity table, not a certificate.
"""
import math

ALPHA = 12 / 25
CAP4, CAP5, CAPT = 776026197, 1603011704, 1135350370
E4, E5, XT = 24558997.5, 45049062.5, 36098785
EPS4, TAIL5, TAILT = 0.000157056, 1.049e-3, 2.189e-21
EVEN, ODD, THETA5 = 0.017913084, 0.003845529, 0.126110
FIXED = 0.003279282600 + 0.000000001500 + 0.008561429385 + 0.119194 + 0.089525291961 + 1e-12

def rows(eta, theta5):
    g = lambda k: (1 - 2.0 ** -79) * (1 - eta) ** k
    a4 = g(8) * (1 - 31 * E4 / CAP4)
    rbar = (a4 + 1 - g(8)) / (a4 - EPS4)
    t4ex = math.exp(-4096 * (a4 - EPS4))
    x5 = g(7) * (1 - 31 * E5 / CAP5)
    p5 = x5 - theta5
    if p5 <= 0:
        return None
    t5e = rbar * TAIL5
    t5s = (rbar * EVEN + ODD) / theta5
    t5ex = math.exp(-4096 * p5)
    ttin = TAILT / p5
    ttex = math.exp(-4096 * g(5) * (1 - 31 * XT / CAPT))
    return dict(a4=a4, rbar=rbar, x5=x5, p5=p5, B=FIXED + t4ex + t5e + t5s + t5ex + ttin + ttex)

def best(eta):
    lo = min((rows(eta, t / 1e6)["B"], t / 1e6) for t in range(100000, 128000, 5) if rows(eta, t / 1e6))
    return lo

def beta_of(eta): return eta * ALPHA / 64

if __name__ == "__main__":
    base = rows(0.00091, THETA5)
    print(f"paper point: eta = 0.00091, beta = {beta_of(0.00091):.4e}, a_4 = {base['a4']:.9f}, "
          f"rbar_4 = {base['rbar']:.9f}, x_5 = {base['x5']:.9f}, p_5min = {base['p5']:.9f}, B = {base['B']:.9f}")
    print(f"{'eta':>10} {'beta':>11} {'rbar_4':>9} {'B(theta5 paper)':>16} {'B(best theta5)':>15} {'theta5':>8} {'loss vs paper':>13}")
    for eta in (0.0, 1e-6, 1e-4, 5e-4, 0.00091, 0.0010, 0.0012, 0.0015, 0.002, 0.0025, 0.003, 0.004, 0.006, 0.01):
        r = rows(eta, THETA5); bb, th = best(eta)
        fixed = f"{r['B']:.6f}" if r else "p_5min<=0"
        print(f"{eta:10.6f} {beta_of(eta):11.4e} {rows(eta, th)['rbar']:9.5f} {fixed:>16} {bb:15.6f} {th:8.5f} {bb - base['B']:13.6f}")
    for target in (0.02, 0.10, 0.18):
        lo, hi = 0.00091, 0.05
        for _ in range(60):
            mid = (lo + hi) / 2
            if best(mid)[0] - base["B"] <= target: lo = mid
            else: hi = mid
        print(f"largest eta with loss <= {target}: {lo:.6f}  (beta <= {beta_of(lo):.4e}; 64 beta/alpha form)")
