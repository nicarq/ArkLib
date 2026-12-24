"""Exact arithmetic behind the [exact] labels of report.md (s08-quoted-results)."""
import math, sys
from fractions import Fraction as Fr
ok = True
def chk(name, cond):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name)

q = 2**32 - 99
# gadget lift rule, paper lines 1381-1406: x~ in [-M_k, T_k] for every residue
for b, k in [(8, 11), (16, 8), (32, 7), (64, 6), (2, 32)]:
    r = (b**k - 1) // (b - 1)
    Tk, Mk = (b // 2 - 1) * r, (b // 2) * r
    T = min(Tk, q // 2)
    chk(f"lift rule base {b} depth {k}: b^k >= q, T+1-q >= -M_k, T <= T_k",
        b**k >= q and T + 1 - q >= -Mk and T <= Tk)
# (147) intervals of completeness-final 2.5
for b, d, M, T in [(8, 6, 149796, 112347), (16, 3, 2184, 1911), (32, 2, 528, 495), (64, 2, 2080, 2015)]:
    r = (b**d - 1) // (b - 1)
    chk(f"(147) base {b} depth {d} gives [-{M}, {T}]", (b // 2) * r == M and (b // 2 - 1) * r == T)
# Corollary 10.26 / 10.35(ii): eta^2 = 64 Gamma^2 S_max, Gamma = 13
k = 64 * 13 * 13
for name, cap, key in [("L4", 776026197, 2**43), ("L5 C1", 1603011704, 2**44),
                       ("L5 published", 1457283367, 2**44), ("T", 1135350370, 2**44)]:
    chk(f"{name}: 64*13^2*cap = 2^{math.log2(k*cap):.3f} <= key 2^{int(math.log2(key))} and > key/2",
        key // 2 < k * cap <= key)
chk("largest L5 cap inside key 2^44 is 1,626,496,490", 2**44 // k == 1626496490)
# (83): canonical width of E_resp is fixed by S_max
chk("E_resp width: L5 published and C1 caps both need 31 bits; L4 30 bits",
    (1457283367).bit_length() == 31 == (1603011704).bit_length() and (776026197).bit_length() == 30)
# Lemma 6.4 with (87'): one integer in (-q/2, q/2)
chk("(87'): 4096*63*63 < q/2", 2 * 4096 * 63 * 63 < q)
chk("|z_u^Z| <= 63 + 64*32 = 2111 < q/2 (centred lift used by Corollary 10.26)", 2 * (63 + 64 * 32) < q)
# (213) at Q = Q_dig = 2^64
Q = 2**64
eps = Fr(Q * (Q - 1) // 2 + 2 * Q * Q, 2**256)
chk(f"(213) at Q = Q_dig = 2^64 is 2^{math.log2(eps):.2f} <= 2^-125", eps <= Fr(1, 2**125))
# fold stage read as one address (code: one squeezed message per group): weight W/|C| stays below the ring term
E = q**4
for name, W, logC in [("L0", 1024, 128.088), ("L1", 110, 129.621), ("L2", 30, 129.621), ("L3", 12, 129.621),
                      ("L4", 8, 128.0), ("L5", 7, 128.0), ("T", 5, 128.0)]:
    chk(f"{name}: W/|C| = 2^{math.log2(W) - logC:.2f} < 4095/|E| = 2^{math.log2(4095) - math.log2(E):.2f}",
        math.log2(W) - logC < math.log2(4095) - math.log2(E))
# (215) ceiling
chk("(215): log2|E| - log2 4096 = 116.0", abs(math.log2(E) - 12 - 116) < 1e-6)
sys.exit(0 if ok else 1)
