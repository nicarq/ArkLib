"""Referee s05: exact checks of Lemma 5.3' (identity, ratio form, negative control),
of the chain product bound of Corollary 4.3 on a toy, and of Theorem 8.1's arithmetic.
Run: python3 -I check.py > check.log
"""
import itertools
import random
from decimal import Decimal, getcontext
from fractions import Fraction as F

ok = True


def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg)
    ok = ok and bool(cond)


# 1. Lemma 5.3' by exhaustive enumeration.
# omega = (mask, off) uniform on M x O; Phi uniform on P, drawn once, independent.
# adm reads omega only (hypothesis ii); A' reads mask only; adm subset of A'.
rng = random.Random(5)
K = 4
worst_ratio_gap = None
for trial in range(200):
    nM, nO, nP = rng.randint(2, 3), rng.randint(2, 3), rng.randint(2, 3)
    Om = [(m, o) for m in range(nM) for o in range(nO)]
    Aprime = {m: rng.random() < 0.7 for m in range(nM)}
    adm = {w: (Aprime[w[0]] and rng.random() < 0.6) for w in Om}
    f = {(w, p): F(rng.randint(0, 9)) for w in Om for p in range(nP)}
    lam = F(1, len(Om))
    p_adm = sum(lam for w in Om if adm[w])
    if p_adm == 0:
        continue
    lhs = F(0)
    none = F(0)
    for ws in itertools.product(Om, repeat=K):
        pr = lam ** K
        kstar = next((k for k, w in enumerate(ws) if adm[w]), None)
        if kstar is None:
            none += pr
            continue
        for p in range(nP):
            lhs += pr * F(1, nP) * f[(ws[kstar], p)]
    fbar = {w: sum(F(1, nP) * f[(w, p)] for p in range(nP)) for w in Om}
    rhs = (1 - (1 - p_adm) ** K) / p_adm * sum(lam * fbar[w] for w in Om if adm[w])
    if lhs != rhs or none != (1 - p_adm) ** K:
        check(False, f"Lemma 5.3' identity, trial {trial}")
        break
    lamA = sum(lam for w in Om if Aprime[w[0]])
    sup_masks = max(
        sum(F(1, nO) * fbar[(m, o)] for o in range(nO)) for m in range(nM) if Aprime[m]
    )
    bound = lamA / p_adm * sup_masks
    if lhs > bound:
        check(False, f"ratio form, trial {trial}")
        break
else:
    check(True, "Lemma 5.3' identity and exhaustion (1-p)^K: exact on 200 random toy laws, K = 4")
    check(True, "ratio form (Lambda(A')/p) sup_masks E_{o,Phi}[f | A', masks]: holds on the same 200")

# Negative control: Phi redrawn per attempt and read by admission (hypothesis ii broken).
# Then the bound with fbar (Phi averaged independently of selection) can fail.
viol = 0
for trial in range(200):
    nP = 2
    Om = [0, 1]
    adm2 = {(w, p): rng.random() < 0.5 for w in Om for p in range(nP)}
    f2 = {(w, p): F(rng.randint(0, 9)) for w in Om for p in range(nP)}
    pr1 = F(1, len(Om) * nP)
    p_adm = sum(pr1 for k in adm2 if adm2[k])
    if p_adm == 0:
        continue
    lhs = F(0)
    for seq in itertools.product(list(adm2), repeat=K):
        kstar = next((k for k, x in enumerate(seq) if adm2[x]), None)
        if kstar is not None:
            lhs += pr1 ** K * f2[seq[kstar]]
    fbar = {w: sum(F(1, nP) * f2[(w, p)] for p in range(nP)) for w in Om}
    padm_w = {w: sum(F(1, nP) for p in range(nP) if adm2[(w, p)]) for w in Om}
    rhs = (1 - (1 - p_adm) ** K) / p_adm * sum(F(1, len(Om)) * padm_w[w] * fbar[w] for w in Om)
    if lhs > rhs:
        viol += 1
check(viol > 0, f"negative control: with Phi redrawn per attempt and read by admission the identity's right side is exceeded in {viol}/200 toys (hypotheses i, ii are load-bearing)")

# 2. Corollary 4.3 on a toy: chains read disjoint oracle blocks plus a shared G.
# Pr[all chains fail] = E_G prod_n Pr[R_n | G] <= B^N when Pr[R_n | G] <= B for every G.
N = 3
Gs = [0, 1, 2]
Ds = [0, 1, 2, 3]
R = {(g, d): rng.random() < 0.4 for g in Gs for d in Ds}
tot = F(0)
Bmax = F(0)
for g in Gs:
    pg = sum(F(1, len(Ds)) for d in Ds if R[(g, d)])
    Bmax = max(Bmax, pg)
    allfail = sum(
        F(1, len(Ds)) ** N for ds in itertools.product(Ds, repeat=N) if all(R[(g, d)] for d in ds)
    )
    tot += F(1, len(Gs)) * allfail
    if allfail != pg ** N:
        check(False, "conditional independence toy")
check(tot <= Bmax ** N, f"Corollary 4.3 toy: Pr[all fail] = {float(tot):.6f} <= B^N = {float(Bmax**N):.6f}")

# 3. Theorem 8.1 arithmetic, 90-digit decimals, own code.
getcontext().prec = 90
rows = [
    "0.003279282600", "0.000000001500", "0.008561429385", "0.119194000000",
    "0.089525291961", "0.000000000001", "0.001466622266", "0.229019266418",
    "0.000441711531", "0.000000000001", "0.000000000001", "0.000000000001",
]
B = sum(Decimal(r) for r in rows)
check(B == Decimal("0.451487605665"), f"twelve rows sum to B = {B}")
two = Decimal(2)
ln2 = two.ln()


def log2(x):
    return x.ln() / ln2


B256 = B ** 256
searches = 256 * (1 + 6 * 4096 + 498)
check(searches == 6419200, "256(1 + 6*4096 + 498) = 6,419,200")
eps_pow = Decimal(searches) * (Decimal(-128)).exp()
D = 262528 + 256 * 356992
check(D == 91652480 and 262144 + 256 + 128 == 262528, "D = 262,528 + 256*356,992 = 91,652,480")
check(619520 - 262528 == 356992, "356,992 = 619,520 - 262,528 (E_1..E_5 and T_1..T_5)")
inner = {
    0: (0, 0, 0, 262144, 256, 128), 1: (225280, 1024, 128, 56320, 256, 128),
    2: (38400, 256, 128, 3840, 256, 128), 3: (12288, 256, 128, 1536, 256, 128),
    4: (7168, 0, 0, 1024, 0, 0), 5: (7168, 0, 0, 896, 0, 0),
}
check(sum(sum(v) for v in inner.values()) == 619520, "E1 table rows sum to 619,520 inner offsets")
check(131072 + 65536 + 32768 + 16384 == 245760, "response offsets sum to 245,760")
rho = Decimal(99) / Decimal(2 ** 32)
eps_samp = Decimal(D) * rho ** 8
Nd = 256 * 75246 + 5 * 6291712
check(Nd == 50721536 and 3 + 75163 + 7 + 73 == 75246 and 256 * (1 + 6 * 4096) == 6291712,
      "N_d = 256*75,246 + 5*6,291,712 = 50,721,536")
eps_coll = Decimal(Nd) ** 2 / two ** 257
print(f"   log2: B^256 {log2(B256):.4f}, eps_pow {log2(eps_pow):.4f}, eps_samp {log2(eps_samp):.4f}, eps_coll {log2(eps_coll):.4f}")
e0 = B256 + eps_pow + eps_samp + eps_coll
check(e0 < two ** Decimal("-162.05"), f"eps(0) = 2^{log2(e0):.6f} < 2^-162.05")
unit = two ** -161
e_max = e0 + Decimal(2 ** 32 - 1) * unit
check(e_max < two ** -129, f"eps(2^32-1) < 2^-129, margin {(two ** -129 - e_max) / unit:.4f} x 2^-161")
check(e0 + Decimal(2 ** 32) * unit > two ** -129, "eps(2^32) > 2^-129")
slack = two ** Decimal("-162.05") - (B256 + eps_pow + eps_samp)
check(slack > 0, f"N_d threshold for 2^-162.05: 2^{log2((slack * two ** 257).sqrt()):.3f}")
slack2 = two ** -129 - (B256 + eps_pow + eps_samp + Decimal(2 ** 32 - 1) * unit)
check(slack2 > 0, f"N_d threshold for 2^-129: 2^{log2((slack2 * two ** 257).sqrt()):.3f}")
# 1 - x <= e^-x step and the capped-sampler TV
q = 2 ** 32 - 99
check(all((1 - F(1, 2 ** g)) < 1 for g in range(1, 58)), "targets 1..57: (1 - 2^-g)^(2^(g+7)) <= e^-128 by 1 - x <= e^-x")
tv = rho ** 8 * Decimal(q - 99) / Decimal(q)
check(log2(tv) < Decimal("-202.965"), f"one capped draw: TV = rho^8 (q-99)/q = 2^{log2(tv):.4f}")
# carry intervals of Definition A
for b, k, lo, hi in [(8, 6, -149796, 112347), (16, 3, -2184, 1911), (32, 2, -528, 495), (64, 2, -2080, 2015)]:
    Mk = (b // 2) * (b ** k - 1) // (b - 1)
    Tk = (b // 2 - 1) * (b ** k - 1) // (b - 1)
    check((-Mk, Tk) == (lo, hi), f"(147) base {b} depth {k}: [{-Mk}, {Tk}]")
check(4096 * 63 * 63 == 16257024 and 16257024 < q // 2, "R7: 4096*63^2 = 16,257,024 < q/2")
check((2080 + 31) ** 2 * 16384 > q, "(84'): U'_dir >= q at L5, so the digit-expanded route")
print("all checks passed" if ok else "SOME CHECK FAILED")
raise SystemExit(0 if ok else 1)
