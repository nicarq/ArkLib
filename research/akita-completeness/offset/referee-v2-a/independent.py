#!/usr/bin/env python3
"""Independent recomputation for the referee report on completeness-v2.md.

Usage: python3 -I independent.py > independent.log

Parts:
  A. Packing map ported from pack_tensor_base_lift_i8_digits (akita-types field_reduction.rs:362,
     revision 999b59f0) and the claims of Lemma 5.4 Step 5a: omega, w, A_j = 392, uncorrelated
     packed coordinates, exact E[Xi | mask] for arbitrary masks (exact covariance algebra).
  B. Layout counts of S_3 (m_e, N(e)) and S_5 (even/odd digit kinds) from the cell-index rules.
  C. Colex law (own implementation), W*, E z_2^2, E_Q, E||K_r||_F^2, sum d_k^2, Var(Xi), E(sum T)^2,
     V_X, V_t and the five parts of T_4in at the document's parameters.
  D. Stage constants mu_5, V_5, M_5, m*, V_T, tails, rbar_4, exhaustion terms, B, B^256, total.
  E. B from the per-term values printed in the document (Section 8 table) and in v2.log.

Field-digit moments are computed here by direct recursion over digit blocks (own code) and checked
by brute force on a small modulus. Cited inputs taken as given and marked 'cited': rho_0, rho_1,
rho_2, pi_3, even, odd(cap_L4), eps(E*_4), g_k = (1 - 2^-79)(1 - 0.00091)^k.
"""
import math
import random
from decimal import Decimal, getcontext, ROUND_CEILING
from fractions import Fraction as F
from math import comb, isqrt

getcontext().prec = 90
D = 128
Q = 2**32 - 99


# ---------------------------------------------------------------- A. packing

def pack(digits):
    """Port of pack_tensor_base_lift_i8_digits::<128>(digits, 4, 4) for one ring element."""
    assert len(digits) == D
    k, half, step = 4, D // 8, D // 8
    out = [0] * D
    it = iter(digits)
    for idx in range(D // k):
        co = [next(it) for _ in range(k)]
        if idx < half:
            sh = idx
            out[sh] += co[0]
            for j in range(1, k):
                out[sh + j * step] += co[j]
                out[sh + D - j * step] -= co[j]
        else:
            sh = idx - half + D // 2
            out[sh] += co[0]
            for j in range(1, k):
                out[sh + j * step] += co[j]
                out[sh - j * step] += co[j]
    return out


def pack_matrix():
    cols = []
    for j in range(D):
        e = [0] * D
        e[j] = 1
        cols.append(pack(e))
    return [[cols[j][x] for j in range(D)] for x in range(D)]  # P[x][j]


def part_a():
    print("## A. packing map (ported from the Rust source)")
    P = pack_matrix()
    omega = [sum(v * v for v in P[x]) for x in range(D)]
    w = [sum(P[x][j] ** 2 for x in range(D)) for j in range(D)]
    singles = [x for x in range(D) if omega[x] == 1]
    print(f"single physical coordinates: {singles[0]}..{singles[15]} and {singles[16]}..{singles[31]} ({len(singles)})")
    assert singles == list(range(16)) + list(range(64, 80))
    assert all(o in (1, 2) for o in omega) and sum(omega) == 224
    assert w == [1 if j % 4 == 0 else 2 for j in range(D)], "logical weights"
    print("logical weights: w_j = 1 iff j = 0 mod 4, else 2 (asserted); sum w = 224, sum w^2 =", sum(x * x for x in w))
    # P P^T diagonal = Omega  (uncorrelated packed coordinates for i.i.d. centred digits)
    for x in range(D):
        for y in range(D):
            ip = sum(P[x][j] * P[y][j] for j in range(D))
            assert ip == (omega[x] if x == y else 0)
    print("P P^T = diag(omega) exactly (asserted): packed coordinates of i.i.d. centred digits are uncorrelated")
    # pair structure and distances
    dist = set()
    for x in range(16, 64):
        js = [j for j in range(D) if P[x][j]]
        partner = [y for y in range(80, D) if [j for j in range(D) if P[y][j]] == js]
        assert len(js) == 2 and len(partner) == 1
        assert sorted(P[x][j] for j in js) == [1, 1] and sorted(P[partner[0]][j] for j in js) == [-1, 1]
        dist.add(partner[0] - x)
    print(f"48 pairs (a+b at x in [16,64), b-a at x'), x' - x in {sorted(dist)}")
    A = [sum(w[kk] * omega[(kk - j) % D] for kk in range(D)) for j in range(D)]
    print(f"A_j = sum_k w_k omega_(k-j): values {sorted(set(A))} over all 128 shifts")
    assert set(A) == {392}
    # exact E||c * Pack(xi)||_w^2 / sigma^2 = tr(W C P P^T C^T) for arbitrary masks, negacyclic ring
    rng = random.Random(1)

    def conv_matrix(c):
        C = [[0] * D for _ in range(D)]
        for j, s in c:
            for x in range(D):
                kk = x + j
                if kk < D:
                    C[kk][x] += s
                else:
                    C[kk - D][x] -= s
        return C

    def mean_coeff(c):
        C = conv_matrix(c)
        return sum(w[kk] * sum(omega[x] * C[kk][x] ** 2 for x in range(D)) for kk in range(D))

    tests = [[(j, rng.choice((1, -1))) for j in rng.sample(range(D), 31)] for _ in range(40)]
    tests.append([(j, 1) for j in range(31)])                    # consecutive support
    tests.append([(4 * j, -1) for j in range(31)])               # all multiples of 4
    tests.append([(j, 1) for j in range(16)] + [(64 + j, -1) for j in range(15)])  # hits x and x+64
    vals = {mean_coeff(c) for c in tests}
    print(f"E||c Pack(xi)||_w^2 / sigma^2 over {len(tests)} masks (random and structured): {sorted(vals)}; 31*392 = {31 * 392}")
    assert vals == {31 * 392}
    Dval = F(31 * 392 * 85, 4) * 4688
    print(f"D = 31*392*(85/4)*4688 = {Dval} (document: 1,210,582,240)")
    assert Dval == 1210582240
    return w, omega


# ---------------------------------------------------------------- B. layout counts

def part_b():
    print("\n## B. layout counts from the cell-index rules of premise L")
    m, nbr = [], []
    cols = {}
    for r in range(6):
        for e in range(512):
            cols.setdefault((512 * r + e) // 3, set()).add(e)
    for e in range(512):
        kinds = []
        for r in range(12):
            n = 512 * r + e
            if r < 6:
                kinds.append("top" if n % 3 == 2 else "low")
            elif n < 3072 + 330 * 8:
                kinds.append("field")
            elif n < 5904:
                kinds.append("bin")
            else:
                kinds.append("zero")
        assert kinds[:6].count("top") == 2
        assert len({(512 * r + e) // 3 for r in range(6)}) == 6
        m.append(sum(kk in ("low", "field") for kk in kinds))
        s = set()
        for r in range(6):
            s |= cols[(512 * r + e) // 3]
        nbr.append(len(s))
    print(f"S_3: m_e in {sorted(set(m))}, sum {sum(m)}, sum of squares {sum(x * x for x in m)}, max |N(e)| {max(nbr)}; "
          f"field cells {330 * 8}, binary cells {5904 - 3072 - 330 * 8}")
    assert sum(m) == 4688 and sum(x * x for x in m) == 42992 and max(nbr) == 5
    for p in range(128):
        resp = {(128 * r + p) % 2 for r in range(4)}
        fld = {(128 * (r - 4) + p) % 6 for r in range(4, 7)}
        assert resp == {p % 2} and fld == ({0, 2, 4} if p % 2 == 0 else {1, 3, 5})
    print("S_5: even positions hold 4 low planes and field digits {0,2,4}; odd positions 4 top planes and {1,3,5} (asserted)")
    return m, nbr


# ---------------------------------------------------------------- helpers

def sqrt_up(v, scale=10**24):
    v = F(v)
    s = F(isqrt(v.numerator * scale * scale // v.denominator) + 1, scale)
    assert s * s >= v
    return s


def dec_up(x):
    x = F(x)
    return (Decimal(x.numerator) / Decimal(x.denominator)).next_plus()


def exp_up(x):
    """Upper bound of e^x as a Decimal (x a Fraction), 90 digits."""
    return dec_up(x).exp().next_plus()


def cantelli(V, t):
    return F(1) if t <= 0 else F(V) / (F(V) + F(t) ** 2)


def bernstein(V, M, t):
    return exp_up(-F(t) ** 2 / (2 * (F(V) + F(M) * F(t) / 3)))


def tail(V, M, t):
    c = dec_up(cantelli(V, t))
    b = bernstein(V, M, t)
    return min(c, b)


def colex_pi(n_total=2**98, kw=31, size=D):
    """Inclusion probabilities of the first n_total weight-kw subsets of [0,size) in colex order."""
    pi = [F(0)] * size
    rem, top, fixed = n_total, size, []
    for kk in range(kw, 0, -1):
        a = None
        for x in range(top - 1, kk - 1, -1):
            if comb(x, kk) <= rem:
                a = x
                break
        if a is None:
            raise AssertionError("no cylinder")
        cnt = comb(a, kk)
        wgt = F(cnt, n_total)
        for f in fixed:
            pi[f] += wgt
        for t in range(a):
            pi[t] += wgt * F(kk, a)
        rem -= cnt
        fixed.append(a)
        top = a
        if rem == 0:
            break
    assert rem == 0 and sum(pi) == kw
    return pi


def uniform_digit(b):
    vals = range(-b // 2, b // 2)
    e2 = F(sum(v * v for v in vals), b)
    e4 = F(sum(v**4 for v in vals), b)
    return e2, e4 - e2 * e2


def field_moments(b, depth, q=Q):
    """Exact (E f, Var f, max f) of f = sum of squared balanced digits of the representative of a
    uniform element of Z_q, representative window as in budget.field_range. Recursion on the top digit."""
    h = b // 2
    reach = (h - 1) * (b**depth - 1) // (b - 1)
    lo, hi = -(q - 1) // 2, (q - 1) // 2
    if hi > reach:
        hi, lo = reach, reach - q + 1

    full = {}

    def full_block(d):
        # all digit strings of length d with digits in [-h, h-1]: (count, sum f, sum f^2, max f)
        if d == 0:
            return 1, 0, 0, 0
        if d not in full:
            n, s1, s2, mx = full_block(d - 1)
            q2 = sum(v * v for v in range(-h, h))
            q4 = sum(v**4 for v in range(-h, h))
            full[d] = (b * n, n * q2 + b * s1, n * q4 + 2 * q2 * s1 + b * s2, mx + h * h)
        return full[d]

    def rng(lo_, hi_, d):
        # x in [lo_, hi_] with exactly d balanced digits, top digit unrestricted
        if lo_ > hi_:
            return 0, 0, 0, 0
        if d == 1:
            vals = range(lo_, hi_ + 1)
            if hi_ - lo_ > 10**6:
                raise AssertionError
            return hi_ - lo_ + 1, sum(v * v for v in vals), sum(v**4 for v in vals), max(lo_ * lo_, hi_ * hi_)
        bk = b ** (d - 1)
        ck = h * (bk - 1) // (b - 1)     # low part ranges over [-ck, bk - 1 - ck]
        tlo, thi = (lo_ + ck) // bk, (hi_ + ck) // bk
        tot = [0, 0, 0, 0]
        for t in range(tlo, thi + 1):
            l0 = max(lo_, t * bk - ck) - t * bk
            l1 = min(hi_, t * bk - ck + bk - 1) - t * bk
            if l0 == -ck and l1 == bk - 1 - ck:
                n, s1, s2, mx = full_block(d - 1)
            else:
                n, s1, s2, mx = rng_low(l0, l1, d - 1)
            tot[0] += n
            tot[1] += s1 + n * t * t
            tot[2] += s2 + 2 * t * t * s1 + n * t**4
            tot[3] = max(tot[3], mx + t * t)
        return tuple(tot)

    def rng_low(l0, l1, d):
        # low part with d digits all in [-h, h-1], value in [l0, l1]
        if d == 1:
            vals = range(l0, l1 + 1)
            return l1 - l0 + 1, sum(v * v for v in vals), sum(v**4 for v in vals), max(l0 * l0, l1 * l1)
        return rng(l0, l1, d)

    n, s1, s2, mx = rng(lo, hi, depth)
    assert n == q
    mean = F(s1, n)
    return mean, F(s2, n) - mean * mean, mx


def brute_field(b, depth, q):
    h = b // 2
    reach = (h - 1) * (b**depth - 1) // (b - 1)
    lo, hi = -(q - 1) // 2, (q - 1) // 2
    if hi > reach:
        hi, lo = reach, reach - q + 1
    fs = []
    for x in range(lo, hi + 1):
        f, y = 0, x
        for kk in range(depth):
            if kk == depth - 1:
                d = y
            else:
                d = ((y + h) % b) - h
                y = (y - d) // b
            f += d * d
        fs.append(f)
    mean = F(sum(fs), len(fs))
    return mean, F(sum(v * v for v in fs), len(fs)) - mean * mean, max(fs)


# ---------------------------------------------------------------- C. L4 entry

def part_c(w, omega, m, nbr):
    print("\n## C. L4 entry constants (Lemma 5.4), own colex law and own field moments")
    for (b_, d_, q_) in ((4, 3, 53), (4, 4, 251), (8, 3, 509), (16, 3, 3001), (4, 5, 1021)):
        assert field_moments(b_, d_, q_) == brute_field(b_, d_, q_), (b_, d_, q_)
    print("field-digit recursion equals brute force on 5 small (b, depth, q) cases (asserted)")
    pi = colex_pi()
    print(f"colex: pi_127 = {float(pi[127]):.6f}, pi_126 = {float(pi[126]):.6f}, pi_0 = {float(pi[0]):.6f}, sum = {sum(pi)}")
    wstar = max(sum(w[j] * pi[(j - i) % D] for j in range(D)) for i in range(D))
    ez2 = 30 * 256 * sum(sorted(pi, reverse=True)[:56])
    s2 = F(85, 4)
    vals = [F(2 * v + 1, 2) for v in range(-8, 8)]
    assert sum(v * v for v in vals) / 16 == s2
    m4 = sum(v**4 for v in vals) / 16
    assert m4 <= 3 * s2 * s2
    sum_m = sum(m)
    Dm = 31 * 392 * s2 * sum_m
    mean_cells = sum_m * 56
    top_cells = 1024 * 224 * (ez2 / 65536 + F(1, 4))
    bin_cells = 192 * 224
    EQ = wstar * (mean_cells + top_cells + bin_cells)
    s_k = [sum(omega[x] * pi[(kk - x) % D] for x in range(D)) for kk in range(D)]
    diag = sum(w[kk] ** 2 * 62 * s_k[kk] for kk in range(D))
    off = 4 * sum(o * o for o in omega) * (930 + 30)
    EK1 = diag + off
    Sd2 = sum((w[kk] * s_k[kk]) ** 2 for kk in range(D))
    var_xi = 2 * s2 * s2 * sum(me * EK1 + me * (me - 1) * Sd2 for me in m)
    kop = max(nbr[e] * 4 * 31 * 31 * m[e] for e in range(512))
    ET2 = s2 * kop * EQ
    sdX = sqrt_up(var_xi) + 2 * sqrt_up(ET2)
    VX = sdX * sdX
    Ez = Dm + EQ
    WT = 512 * 224
    Vt = 2 * (Ez / 1024 + sqrt_up(WT * Ez) / 32 + F(WT, 4))
    e2_32, v2_32 = uniform_digit(32)
    mf32, vf32, mx32 = field_moments(32, 7)
    muU = WT * e2_32
    muF = 108 * 224 * mf32
    VLF = 512 * 416 * v2_32 + 108 * 416 * vf32
    MLF = max(2 * (256 - e2_32), 2 * (mx32 - mf32))
    TV = F(330 * 128 * 99, 2**32)
    base = muU + muF + 192 * 224 + F(WT, 4) + Dm / 1024
    print(f"W* = {float(wstar):.6f}; E z_2^2 <= {float(ez2):.3f}; E_Q = {float(EQ):,.1f}; D = {float(Dm):,.1f}")
    print(f"E||K_r||_F^2 <= {float(diag):,.1f} + {off:,} = {float(EK1):,.1f}; sum d_k^2 = {float(Sd2):,.1f}")
    print(f"Var(Xi) <= {float(var_xi):,.0f}; kop = {kop:,}; E(sum T)^2 <= {float(ET2):,.0f}; V_X <= {float(VX):,.0f}; V_t <= {float(Vt):,.1f}")
    print(f"mu_U = {float(muU):,.1f}; mu_F = {float(muF):,.3f}; V_LF = {float(VLF):,.0f}; M_LF = {float(MLF):,.3f}; TV = {float(TV):.6e}")
    print(f"base of E*_4 = {float(base):,.1f}; mean bound = {float(base + EQ / 1024):,.1f}")
    dF, dt, s, q = 192871, 37656, 254883, 567090
    parts = dict(tv=dec_up(TV), fresh=tail(VLF, MLF, dF), top=dec_up(cantelli(Vt, dt)),
                 X=dec_up(cantelli(VX, 1024 * s)), Q=dec_up(EQ / (1024 * q)))
    T4in = sum(parts.values())
    E4 = base + dF + dt + s + q
    print("T_4in parts at the document's parameters: " + ", ".join(f"{k} {v:.9f}" for k, v in parts.items()))
    print(f"T_4in = {T4in:.12f} (document 0.089525292); E*_4 = {float(E4):,.1f} (document 24,558,997.5)")
    return T4in, E4


# ---------------------------------------------------------------- D. later stages and the total

def g_rows(k):
    return (1 - F(1, 2**79)) * (1 - F(91, 100000)) ** k


def resp_stage(polys, rings, zeta):
    e2, v2 = uniform_digit(64)
    mf, vf, mx = field_moments(64, 6)
    w1, w2 = 224, 416
    mean = polys * w1 * e2 + F(polys * w1, 4) + rings * w1 * mf + F(2 * zeta, 4096)
    sd = sqrt_up(polys * w2) * (sqrt_up(v2) + F(1, 2)) + 2 * sqrt_up(zeta) / 64
    V = sd * sd + rings * w2 * vf
    M = max(2 * (1024 - e2) + 2 * (2 * sqrt_up(zeta) / 64 + 1), 2 * (mx - mf))
    return mean, V, M


def part_d(T4in, E4):
    print("\n## D. stages after L4 and the total (configuration C1)")
    cap4, cap5, capT = 776026197, 1603011704, 1135350370
    assert cap5 == math.ceil(F(1457283367 * 11, 10)) and 64 * 169 * cap5 < 2**44 < 64 * 169 * 1626496491
    print(f"cap_L5 = ceil(1.1 * 1,457,283,367) = {cap5:,}; 64*13^2*cap = 2^{math.log2(64 * 169 * cap5):.4f} < 2^44 (asserted)")
    g8, g7, g5 = g_rows(8), g_rows(7), g_rows(5)
    eps4 = F(157056, 10**9)          # cited: eps(E*_4), v2.log (rounded up)
    even = F(17913084, 10**9)        # cited: hr.md Lemma 4.1 as read by v2.py (rounded up)
    odd = F(3845529, 10**9)          # cited: finish.odd_worst at cap_L4 (rounded up)
    rho0, rho1, rho2, pi3 = F(32792826, 10**10), F(15, 10**10), F(1712285877, 2 * 10**11), F(119194, 10**6)
    d5, th5, xT = 572607, F(126110, 10**6), 36098785
    a4 = g8 * (1 - 31 * E4 / cap4)
    p4 = a4 - eps4
    rbar = (a4 + 1 - g8) / p4
    T4ex = exp_up(-4096 * p4)
    mu5, V5, M5 = resp_stage(256, 64, cap4)
    E5 = mu5 + d5
    tail5 = tail(V5, M5, d5)
    T5E = dec_up(rbar) * tail5
    T5pi = dec_up((rbar * even + odd) / th5)
    x5 = g7 * (1 - 31 * E5 / cap5)
    p5 = x5 - th5
    T5ex = exp_up(-4096 * p5)
    mT, VT, MT = resp_stage(128, 63, cap5)
    assert mT < xT <= capT // 31 and capT <= 49152**2
    r = isqrt(capT)
    assert 16384 * 9 + (2 * 128 * (r + 1)) // 256 <= 196608
    tailT = tail(VT, MT, xT - mT)
    TTin = tailT / dec_up(p5).next_minus().next_minus()
    TTex = exp_up(-4096 * g5 * (1 - F(31 * xT, capT)))
    delta = F(94, Q**4) + F(1, 2**141)
    print(f"1 - g_8 = {float(1 - g8):.9f}; a_4 = {float(a4):.9f}; p_4 >= {float(p4):.9f}; rbar_4 = {float(rbar):.9f}")
    print(f"mu_5 = {float(mu5):,.1f}; V_5 = {float(V5):,.0f}; M_5 = {float(M5):,.1f}; E*_5 = {float(E5):,.1f}; tail_5 = {tail5:.4e}")
    print(f"x_5 = {float(x5):.9f}; p_5min = {float(p5):.9f}; m* = {float(mT):,.1f}; V_T = {float(VT):,.0f}; M_T = {float(MT):,.1f}; tail_T = {tailT:.4e}")
    terms = dict(rho0=dec_up(rho0), rho1=dec_up(rho1), rho2=dec_up(rho2), pi3=dec_up(pi3), T4in=T4in, T4ex=T4ex,
                 T5in_E=T5E, T5in_pi=T5pi, T5ex=T5ex, TTin=TTin, TTex=TTex, delta=dec_up(delta))
    for k, v in terms.items():
        print(f"   {k:8s} {v:.12f}   ({v:.4e})")
    B = sum(terms.values())
    print(f"B <= {B:.12f} (document: 0.451487606)")
    finish(B, "own recomputation")
    return B


def finish(B, label):
    ln2 = Decimal(2).ln()
    lgB = (B.ln() / ln2).next_plus()
    b256 = (256 * lgB)
    searches = 256 * (1 + 6 * 4096) + 256 * 498
    assert searches == 6419200 and 256 * (1 + 6 * 4096) == 6291712
    eps_pow = Decimal(searches) * exp_up(F(-128))
    eZ = dec_up(F(94, Q**4))
    eF = dec_up(F(1, 2**141))
    total = (Decimal(2) ** b256).next_plus() + eps_pow + eZ + eF
    lg = lambda x: x.ln() / ln2
    nmin = math.ceil(Decimal(128) / -lgB)
    print(f"[{label}] log2 B = {lgB:.6f}; log2 B^256 = {b256:.3f}; smallest N with B^N <= 2^-128: {nmin}")
    print(f"[{label}] eps_pow = 2^{lg(eps_pow):.3f}; eps_Z = 2^{lg(eZ):.4f}; eps_F = 2^-141; total = 2^{lg(total):.6f} "
          f"(document: < 2^-121.4454): {'holds' if lg(total) < Decimal('-121.4454') else 'FAILS'}")
    bmax = Decimal(2) ** (Decimal(-128) / 256)
    print(f"[{label}] headroom: B^256 <= 2^-128 for any B <= {bmax:.6f}")


# ---------------------------------------------------------------- E. B from printed terms

def part_e():
    print("\n## E. B from the document's printed per-term bounds (exact rationals)")
    table = ["0.003279283", "0.0000000015", "0.008561430", "0.119194", "0.089525292", "6.8e-34",
             "0.001466622", "0.229019266", "0.000441712", "1.2e-18", "3.9e-26", "2.8e-37"]
    log12 = ["0.003279282600", "0.000000001500", "0.008561429385", "0.119194000000", "0.089525291961",
             "0.000000000001", "0.001466622266", "0.229019266418", "0.000441711531", "0.000000000001",
             "0.000000000001", "0.000000000001"]
    bt = sum(F(x) for x in table)
    bl = sum(F(x) for x in log12)
    print(f"Section 8 table (9 printed digits): sum = {float(bt):.12f}; <= 0.451487606: {bt <= F('0.451487606')}; <= 0.451488: {bt <= F('0.451488')}")
    print(f"v2.log (1e-12 grid): sum = {float(bl):.12f}; <= 0.451487606: {bl <= F('0.451487606')}")
    for name, v in (("table", bt), ("v2.log", bl)):
        # exact check of B^256 <= 2^-293.69  <=>  (B^256 * 2^294)^100 <= 2^31
        lhs = (v**256 * 2**294) ** 100
        print(f"   {name}: B^256 <= 2^-293.69 exactly: {lhs <= 2**31}; B^256 <= 2^-293.70: {(v**256 * 2**294) ** 10 <= 2**3}")
        finish(dec_up(v), name)


def main():
    w, omega = part_a()
    m, nbr = part_b()
    T4in, E4 = part_c(w, omega, m, nbr)
    part_d(T4in, E4)
    part_e()


if __name__ == "__main__":
    main()
