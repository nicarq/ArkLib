#!/usr/bin/env python3
"""Toy run of one F' fold: the honest prover's proof against the verifier of completeness-final.md Section 2.

Ring Z_P[X]/(X^8 + 1), P = 2^31 - 1. Response base 8 with two digits, offset window [-4, 3],
opening base 8 with 11 digits, one negative-binary compression path. Quotient-free route.
Fiat-Shamir is a SHA-256 chain. Offsets follow soundness-final.md E0 and E1: a SHA3-256 side digest
d of the absorbed messages only (oracle H_side, tag T_SIDE), SHAKE256(T_OFF, d, site tag, chunk index), the byte window
sampler, and the Z_q sampler capped at 8 words. Each attempt runs on a preview that absorbs the
attempt nonce and its accepted proof-of-work counter; commit installs the preview's sponge and d.
This is a check of the written equations, not a proof step. Run: python3 -I accept_toy.py
"""
import hashlib
import random
import sys

T_SIDE = b"toy/offset-digest/v9".ljust(32, b"\0")
T_OFF = b"toy/offset-xof/v9".ljust(32, b"\0")
OBJ = {"resp": 1, "t": 2, "F1": 3, "F2": 4, "e": 5, "H1": 6, "H2": 7}
LEVEL = 2
CHUNK = 16
ZQ_WORDS = 8
POW_BITS = 3
P = 2**31 - 1
D = 8
B_RESP, DF = 8, 2
B_OPEN, DOPEN = 8, 11
DBIN = 31
NA_EL = 2
N_A = NA_EL * D
NROW_A = 2
NB = 3
WEIGHT = 3
CAP = 800
BLOCK = 8
W_LO, W_HI = -4, 3
Y_LO = -(B_RESP // 2) * (B_RESP**DF - 1) // (B_RESP - 1)
Y_HI = (B_RESP // 2 - 1) * (B_RESP**DF - 1) // (B_RESP - 1)
BP0 = max(abs(d - o) for d in range(-B_RESP // 2, B_RESP // 2) for o in range(W_LO, W_HI + 1))
BP1 = B_RESP // 2
BPRIME = (BP0, BP1)
PAIRS = [(0, 0), (0, 1), (1, 1)]
SEGS = [list(range(t * BLOCK, (t + 1) * BLOCK)) for t in range(N_A // BLOCK)]

FAILS = []


def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg)
    if not cond:
        FAILS.append(msg)


def le32(x):
    return x.to_bytes(4, "little")


def digest_step(d, m):
    return hashlib.sha3_256(T_SIDE + d + len(m).to_bytes(8, "little") + m).digest()


def site_tag(obj, level=LEVEL, group=0):
    return le32(level) + le32(OBJ[obj]) + le32(group) + bytes(4)


class Transcript:
    def __init__(self):
        self.state = hashlib.sha256(b"toy-fs").digest()
        self.d = hashlib.sha3_256(T_SIDE).digest()
        self.fallbacks = 0

    def absorb(self, label, data):
        m = label.encode() + b"|" + repr(data).encode()
        self.state = hashlib.sha256(self.state + m).digest()
        self.d = digest_step(self.d, m)

    def squeeze_mark(self, label):
        self.state = hashlib.sha256(self.state + b"squeeze|" + label.encode()).digest()

    def fork(self):
        t = Transcript.__new__(Transcript)
        t.state, t.d, t.fallbacks = self.state, self.d, self.fallbacks
        return t

    def field(self, label, n):
        out = [int.from_bytes(hashlib.sha256(self.state + b"chal" + label.encode() + le32(i)).digest(),
                              "little") % P for i in range(n)]
        self.squeeze_mark(label)
        return out

    def pow_check(self, bits):
        h = int.from_bytes(hashlib.sha256(self.state + b"powchk").digest()[:8], "little")
        self.squeeze_mark("powchk")
        return h & ((1 << bits) - 1) == 0

    def xof(self, obj, j, nbytes):
        return hashlib.shake_256(T_OFF + self.d + site_tag(obj) + le32(j)).digest(nbytes)

    def zq_offsets(self, obj, n):
        out = []
        for j in range((n + CHUNK - 1) // CHUNK):
            cnt = min(CHUNK, n - CHUNK * j)
            stream = self.xof(obj, j, 4 * ZQ_WORDS * cnt)
            pos = 0
            for _ in range(cnt):
                for _ in range(ZQ_WORDS):
                    w = int.from_bytes(stream[pos:pos + 4], "little")
                    pos += 4
                    if w < P:
                        break
                else:
                    w %= P
                    self.fallbacks += 1
                out.append(w)
        return out

    def window_offsets(self, n, lo, span):
        assert 256 % span == 0
        out = []
        for j in range((n + CHUNK - 1) // CHUNK):
            cnt = min(CHUNK, n - CHUNK * j)
            out += [lo + b % span for b in self.xof("resp", j, cnt)]
        return out


def grind(tr, bits, every_candidate_in_digest=False):
    d = tr.d
    for ctr in range(1 << (bits + 7)):
        c = tr.fork()
        if every_candidate_in_digest:
            c.d = d
        c.absorb("pow", ctr)
        if c.pow_check(bits):
            return ctr, c
        d = c.d
    raise RuntimeError("proof of work exhausted")


def rmul(f, g):
    out = [0] * D
    for i, fi in enumerate(f):
        if fi:
            for j, gj in enumerate(g):
                k = i + j
                if k < D:
                    out[k] += fi * gj
                else:
                    out[k - D] -= fi * gj
    return [x % P for x in out]


def rev(f, a):
    s = 0
    for c in reversed(f):
        s = (s * a + c) % P
    return s


def kernel(f, a):
    """kappa_{f,alpha}(k) = ((f X^k) mod X^D + 1)(alpha), the reduced weight of Lemma 7.3 (line 3506)."""
    return [rev(rmul(f, [1 if j == k else 0 for j in range(D)]), a) for k in range(D)]


def window(b, k):
    m = (b // 2) * (b**k - 1) // (b - 1)
    t = (b // 2 - 1) * (b**k - 1) // (b - 1)
    return m, min(t, P // 2)


def digits(v, b, k, drop_carry=False):
    out = []
    for _ in range(k):
        d = (v + b // 2) % b - b // 2
        out.append(d)
        v = (v - d) // b
    if not drop_carry:
        assert v == 0, "final carry would be dropped"
    return out


def decompose_field(x, b, k):
    """Paper lift rule (lines 1381 to 1406): x~ = x if x <= T else x - q, then exact balanced digits."""
    m, t = window(b, k)
    xt = x if x <= t else x - P
    assert -m <= xt <= t
    return digits(xt, b, k)


def recompose(ds, b):
    return sum(d * b**i for i, d in enumerate(ds))


def eq_table(r):
    t = [1]
    for ri in r:
        t = [x * (1 - ri) % P for x in t] + [x * ri % P for x in t]
    return t


def mle(table, r):
    e = eq_table(r)
    return sum(a * b for a, b in zip(e, table)) % P


def lagrange(evals, r):
    n = len(evals)
    total = 0
    for i in range(n):
        num, den = 1, 1
        for j in range(n):
            if j != i:
                num = num * (r - j) % P
                den = den * (i - j) % P
        total = (total + evals[i] * num * pow(den, P - 2, P)) % P
    return total


def sc_prove(tables, f, deg, tr, label):
    tabs = [list(t) for t in tables]
    msgs, rs = [], []
    while len(tabs[0]) > 1:
        half = len(tabs[0]) // 2
        evals = []
        for t in range(deg + 1):
            s = 0
            for k in range(half):
                s += f([(tb[2 * k] + t * (tb[2 * k + 1] - tb[2 * k])) % P for tb in tabs])
            evals.append(s % P)
        msgs.append(evals)
        tr.absorb(label, evals)
        r = tr.field(label, 1)[0]
        rs.append(r)
        tabs = [[(tb[2 * k] + r * (tb[2 * k + 1] - tb[2 * k])) % P for k in range(half)] for tb in tabs]
    return msgs, rs


def sc_verify(msgs, claim, tr, label):
    rs = []
    for evals in msgs:
        if (evals[0] + evals[1]) % P != claim % P:
            return None, None
        tr.absorb(label, evals)
        r = tr.field(label, 1)[0]
        rs.append(r)
        claim = lagrange(evals, r)
    return claim, rs


def qsq(s):
    v = 1
    for j in range(B_RESP // 2):
        v = v * (s - j * (j + 1)) % P
    return v


# Witness layout (premise L4 of completeness-final.md: plane a of ring element j at j*DF*D + a*D + k).
def pi(u, a):
    return (u // D) * DF * D + a * D + (u % D)


OFF_T = N_A * DF
OFF_E = OFF_T + NB * NROW_A * DOPEN * D
OFF_V = OFF_E + NB * DOPEN * D
NW = OFF_V + DBIN * D
MU = (NW - 1).bit_length()
SIZE = 1 << MU
IBIN = range(OFF_V, NW)


def t_cell(i, r, l, k):
    return OFF_T + ((i * NROW_A + r) * DOPEN + l) * D + k


def e_cell(i, l, k):
    return OFF_E + (i * DOPEN + l) * D + k


def v_cell(l, m):
    return OFF_V + l * D + m


def setup(seed):
    g = random.Random(seed)
    A = [[[g.randrange(P) for _ in range(D)] for _ in range(NA_EL)] for _ in range(NROW_A)]
    a = [[g.randrange(P) for _ in range(D)] for _ in range(NA_EL)]
    Dm = [[g.randrange(P) for _ in range(NB * DOPEN * D)] for _ in range(D)]
    Hm = [[g.randrange(P) for _ in range(DBIN * D)] for _ in range(D)]
    return A, a, Dm, Hm


def sparse_challenges(tr):
    vals = tr.field("fold", NB * 2 * WEIGHT)
    cs = []
    for i in range(NB):
        c = [0] * D
        pos = list(range(D))
        for w in range(WEIGHT):
            p = pos.pop(vals[(i * WEIGHT + w) * 2] % len(pos))
            c[p] = 1 if vals[(i * WEIGHT + w) * 2 + 1] % 2 else -1
        cs.append(c)
    return cs


def signed(x):
    x %= P
    return x - P if x > P // 2 else x


def prove(pub, s, conv="N", bug=None, real="b", cap=CAP):
    A, a, Dm, Hm = pub
    tr = Transcript()
    tr.absorb("statement", "toy")
    ut = tr.zq_offsets("t", NB * NROW_A * D)
    t = [[[0] * D for _ in range(NROW_A)] for _ in range(NB)]
    that = {}
    for i in range(NB):
        for r in range(NROW_A):
            acc = [0] * D
            for j in range(NA_EL):
                acc = [(x + y) % P for x, y in zip(acc, rmul(A[r][j], s[i][j]))]
            t[i][r] = acc
            for k in range(D):
                ds = decompose_field((acc[k] + ut[(i * NROW_A + r) * D + k]) % P, B_OPEN, DOPEN)
                for l, d in enumerate(ds):
                    that[(i, r, l, k)] = d
    tr.absorb("C_W", sorted(that.items()))
    ue = tr.zq_offsets("e", NB * D)
    ehat = {}
    for i in range(NB):
        e = [0] * D
        for j in range(NA_EL):
            e = [(x + y) % P for x, y in zip(e, rmul(a[j], s[i][j]))]
        for k in range(D):
            for l, d in enumerate(decompose_field((e[k] + ue[i * D + k]) % P, B_OPEN, DOPEN)):
                ehat[(i, l, k)] = d
    eflat = [ehat[(i, l, k)] for i in range(NB) for l in range(DOPEN) for k in range(D)]
    uh = tr.zq_offsets("H1", D)
    v = [sum(Dm[m][c] * eflat[c] for c in range(len(eflat))) % P for m in range(D)]
    vhat = {}
    for m in range(D):
        for l, d in enumerate(decompose_field((v[m] + uh[m]) % P, 2, DBIN)):
            vhat[(l, m)] = d
    vflat = [vhat[(l, m)] for l in range(DBIN) for m in range(D)]
    pay = [sum(Hm[n][c] * vflat[c] for c in range(len(vflat))) % P for n in range(D)]
    tr.absorb("payload", pay)

    rejected = 0
    for nonce in range(4096):
        pv = tr.fork()
        pv.absorb("nonce", nonce)
        ctr, pv = grind(pv, POW_BITS, every_candidate_in_digest=(bug == "digest_every_pow_candidate"))
        kept = pv.fork()
        o = pv.window_offsets(N_A, W_LO, W_HI - W_LO + 1)
        cs = sparse_challenges(pv)
        z = [0] * N_A
        for i in range(NB):
            for j in range(NA_EL):
                prod = rmul(cs[i], s[i][j])
                for k in range(D):
                    z[j * D + k] += signed(prod[k])
        y = [zz + oo for zz, oo in zip(z, o)]
        norm = sum(x * x for x in z)
        if bug == "admit_z_drop_carry":
            ok = all(Y_LO <= x <= Y_HI for x in z) and norm <= cap and not all(Y_LO <= x <= Y_HI for x in y)
        else:
            ok = all(Y_LO <= x <= Y_HI for x in y) and norm <= cap
        if ok:
            break
        rejected += 1
        if bug == "absorb_rejected":
            tr.absorb("nonce", nonce)
            tr.absorb("pow", ctr)
            tr.pow_check(POW_BITS)
    else:
        raise RuntimeError("exhausted")
    o_seen, cs_seen = o, cs
    if bug == "absorb_rejected":
        tr.absorb("nonce", nonce)
        tr.absorb("pow", ctr)
        tr.pow_check(POW_BITS)
    elif bug == "commit_sponge_only":
        tr.state = kept.state
        tr.d = digest_step(tr.d, b"")
    else:
        tr.state, tr.d = kept.state, kept.d
    o = tr.window_offsets(N_A, W_LO, W_HI - W_LO + 1)
    cs = sparse_challenges(tr)
    if bug is None:
        assert (o, cs) == (o_seen, cs_seen)

    w = [0] * SIZE
    for u in range(N_A):
        for ai, d in enumerate(digits(y[u], B_RESP, DF, drop_carry=(bug == "admit_z_drop_carry"))):
            w[pi(u, ai)] = d
    for (i, r, l, k), d in that.items():
        w[t_cell(i, r, l, k)] = d
    for (i, l, k), d in ehat.items():
        w[e_cell(i, l, k)] = d
    for (l, m), d in vhat.items():
        w[v_cell(l, m)] = d
    if bug == "flip_that":
        c0 = t_cell(0, 0, 0, 0)
        w[c0] = w[c0] + 1 if w[c0] < 3 else w[c0] - 1
    wm = [x % P for x in w]
    tr.absorb("C_W_next", wm)

    alpha = tr.field("alpha", 1)[0]
    tau = tr.field("tau1", NROW_A + 3)
    tau0 = tr.field("tau0", MU)
    zp = [[0] * SIZE for _ in range(DF)]
    for u in range(N_A):
        for ai in range(DF):
            zp[ai][u] = w[pi(u, ai)]
        zp[0][u] -= o[u]
    claims = {}
    for t_i, seg in enumerate(SEGS):
        for (x0, x1) in PAIRS:
            claims[(t_i, x0, x1)] = sum(zp[x0][u] * zp[x1][u] for u in seg) % P
    eresp = sum(x * x for x in z)
    tr.absorb("norm", (eresp, sorted(claims.items())))
    zeta_pair, zeta_norm = tr.field("zeta", 2)

    stab = [x * (x + 1) % P for x in wm]
    eq0 = eq_table(tau0)
    ind = [[1 if x in seg else 0 for x in range(SIZE)] for seg in SEGS]
    zpt = [[x % P for x in zp[ai]] for ai in range(DF)]

    def f1(v):
        e, sv, i0, i1, a0, a1 = v
        val = e * qsq(sv)
        inds = (i0, i1)
        za = (a0, a1)
        acc = 0
        idx = 0
        for t_i in range(len(SEGS)):
            for (x0, x1) in PAIRS:
                acc += pow(zeta_pair, idx, P) * inds[t_i] * za[x0] * za[x1]
                idx += 1
        return (val + zeta_norm * acc) % P

    msgs1, rv = sc_prove([eq0, stab, ind[0], ind[1], zpt[0], zpt[1]], f1, 5, tr, "stage1")
    s_claim = mle(stab, rv)
    zraw = [mle([x % P for x in [w[pi(u, ai)] if u < N_A else 0 for u in range(SIZE)]], rv) for ai in range(DF)]
    zsh = list(zraw)
    zsh[0] = mle(zpt[0], rv)
    zsent = zraw if conv == "N" else zsh
    tr.absorb("leaf", (s_claim, zsent))
    eta, zeta_bin, gamma = tr.field("stage2", 3)

    m_tau, target_q, ubar = relation_weights(pub, alpha, tau, cs, ut, ue, uh, pay, o)
    if real == "a":
        ubar = [0] * SIZE
    eqrv = eq_table(rv)
    mbind = [0] * SIZE
    for u in range(N_A):
        for ai in range(DF):
            mbind[pi(u, ai)] = pow(eta, ai + 1, P) * eqrv[u] % P
    eqbin = [eqrv[x] if x in IBIN else 0 for x in range(SIZE)]
    if conv == "N":
        def f2(v):
            mt, ww, ub, mb, er, eb = v
            return (mt * (ww - ub) + mb * ww + (gamma * er + zeta_bin * eb) * ww * (ww + 1)) % P
    else:
        def f2(v):
            mt, ww, ub, mb, er, eb = v
            return ((mt + mb) * (ww - ub) + (gamma * er + zeta_bin * eb) * ww * (ww + 1)) % P
    msgs2, r2 = sc_prove([m_tau, wm, ubar, mbind, eqrv, eqbin], f2, 3, tr, "stage2")
    vw = mle(wm, r2)
    return {"nonce": nonce, "pow": ctr, "eresp": eresp, "claims": claims, "msgs1": msgs1, "s_claim": s_claim,
            "zsent": zsent, "msgs2": msgs2, "vw": vw, "that": that, "pay": pay, "w": wm, "rejected": rejected,
            "fallbacks": tr.fallbacks}


def relation_weights(pub, alpha, tau, cs, ut, ue, uh, pay, o):
    """Batched rows (104''), (103''), (106') and the last relation of (47), K_2 xi_2 = p, at alpha, reduced weights; realization (b) target V^Q."""
    A, a, Dm, Hm = pub
    m = [0] * SIZE
    kc = [kernel(c, alpha) for c in cs]
    target = 0
    for r in range(NROW_A):
        for i in range(NB):
            for l in range(DOPEN):
                for k in range(D):
                    m[t_cell(i, r, l, k)] += tau[r] * pow(B_OPEN, l, P) * kc[i][k]
            target += tau[r] * sum(ut[(i * NROW_A + r) * D + k] * kc[i][k] for k in range(D))
        for j in range(NA_EL):
            ka = kernel(A[r][j], alpha)
            for ai in range(DF):
                for k in range(D):
                    m[pi(j * D + k, ai)] -= tau[r] * pow(B_RESP, ai, P) * ka[k]
    tf = tau[NROW_A]
    for i in range(NB):
        for l in range(DOPEN):
            for k in range(D):
                m[e_cell(i, l, k)] += tf * pow(B_OPEN, l, P) * kc[i][k]
        target += tf * sum(ue[i * D + k] * kc[i][k] for k in range(D))
    for j in range(NA_EL):
        ka = kernel(a[j], alpha)
        for ai in range(DF):
            for k in range(D):
                m[pi(j * D + k, ai)] -= tf * pow(B_RESP, ai, P) * ka[k]
    td, th = tau[NROW_A + 1], tau[NROW_A + 2]
    apow = [pow(alpha, mm, P) for mm in range(D)]
    for c in range(NB * DOPEN * D):
        i, rem = divmod(c, DOPEN * D)
        l, k = divmod(rem, D)
        m[e_cell(i, l, k)] += td * sum(apow[mm] * Dm[mm][c] for mm in range(D))
    for l in range(DBIN):
        for mm in range(D):
            m[v_cell(l, mm)] -= td * pow(2, l, P) * apow[mm]
            m[v_cell(l, mm)] += th * sum(apow[n] * Hm[n][l * D + mm] for n in range(D))
    target += -td * sum(apow[mm] * uh[mm] for mm in range(D))
    target += th * sum(apow[n] * pay[n] for n in range(D))
    ubar = [0] * SIZE
    for u in range(N_A):
        ubar[pi(u, 0)] = o[u] % P
    return [x % P for x in m], target % P, ubar


def offset_target(pub, alpha, tau, o, reduced):
    """Realization (a): sum_r tau_r (A o)_r(alpha) + tau_fold (a^T o)(alpha), reduced mod X^D + 1 or not."""
    A, a, _, _ = pub
    rows = [(tau[r], A[r]) for r in range(NROW_A)] + [(tau[NROW_A], a)]
    total = 0
    for tr_, mat in rows:
        for j in range(NA_EL):
            oj = [o[j * D + k] % P for k in range(D)]
            if reduced:
                total += tr_ * rev(rmul(mat[j], oj), alpha)
            else:
                total += tr_ * rev(mat[j], alpha) * rev(oj, alpha)
    return total % P


def verify(pub, prf, conv="N", mode="spec", cap=CAP):
    """Returns (accepted, reason). mode selects a deliberately wrong verifier for the negative controls."""
    A, a, Dm, Hm = pub
    tr = Transcript()
    tr.absorb("statement", "toy")
    ut = tr.zq_offsets("t", NB * NROW_A * D)
    tr.absorb("C_W", sorted(prf["that"].items()))
    ue = tr.zq_offsets("e", NB * D)
    uh = tr.zq_offsets("H1", D)
    tr.absorb("payload", prf["pay"])
    nonce = prf["nonce"]
    if not (0 <= nonce < 4096):
        return False, "nonce width"
    tr.absorb("nonce", nonce)
    ctr = prf["pow"]
    if not (0 <= ctr < 1 << (POW_BITS + 7)):
        return False, "proof-of-work width"
    tr.absorb("pow", ctr)
    if not tr.pow_check(POW_BITS):
        return False, "proof of work"
    o = tr.window_offsets(N_A, W_LO, W_HI - W_LO + 1)
    if mode == "no_offset":
        o = [0] * N_A
    cs = sparse_challenges(tr)
    tr.absorb("C_W_next", prf["w"])
    alpha = tr.field("alpha", 1)[0]
    tau = tr.field("tau1", NROW_A + 3)
    tau0 = tr.field("tau0", MU)
    eresp, claims = prf["eresp"], prf["claims"]
    if not (0 <= eresp <= cap):
        return False, "E_resp range"
    recon = 0
    for (t_i, x0, x1), pv in claims.items():
        lift = signed(pv)
        bound = BLOCK * (BPRIME[x0] * BPRIME[x1] if mode != "old_claim_bound" else (B_RESP // 2) ** 2)
        if abs(lift) > bound:
            return False, "per-claim bound"
        recon += (B_RESP ** (2 * x0) if x0 == x1 else 2 * B_RESP ** (x0 + x1)) * lift
    if recon != eresp:
        return False, "reconstruction (88')"
    tr.absorb("norm", (eresp, sorted(claims.items())))
    zeta_pair, zeta_norm = tr.field("zeta", 2)
    cnorm = 0
    idx = 0
    for t_i in range(len(SEGS)):
        for (x0, x1) in PAIRS:
            cnorm += pow(zeta_pair, idx, P) * claims[(t_i, x0, x1)]
            idx += 1
    fin1, rv = sc_verify(prf["msgs1"], zeta_norm * cnorm % P, tr, "stage1")
    if fin1 is None:
        return False, "stage 1 round"
    otil = mle([o[u] % P if u < N_A else 0 for u in range(SIZE)], rv)
    zs = list(prf["zsent"])
    zleaf = list(zs)
    if conv == "N" and mode != "leaf_without_offset":
        zleaf[0] = (zs[0] - otil) % P
    eq0 = 1
    for ri, ti in zip(rv, tau0):
        eq0 = eq0 * (ri * ti + (1 - ri) * (1 - ti)) % P
    inds = [sum(eq_table(rv)[x] for x in seg) % P for seg in SEGS]
    acc = 0
    idx = 0
    for t_i in range(len(SEGS)):
        for (x0, x1) in PAIRS:
            acc += pow(zeta_pair, idx, P) * inds[t_i] * zleaf[x0] * zleaf[x1]
            idx += 1
    if (eq0 * qsq(prf["s_claim"]) + zeta_norm * acc) % P != fin1:
        return False, "stage 1 final (90)"
    tr.absorb("leaf", (prf["s_claim"], zs))
    eta, zeta_bin, gamma = tr.field("stage2", 3)
    m_tau, target_q, ubar = relation_weights(pub, alpha, tau, cs, ut, ue, uh, prf["pay"], o)
    if mode in ("reduced_target", "unreduced_target"):
        target_q = (target_q - offset_target(pub, alpha, tau, o, reduced=(mode == "reduced_target"))) % P
    cbind = sum(pow(eta, ai + 1, P) * zs[ai] for ai in range(DF)) % P
    claim2 = (target_q + cbind + gamma * prf["s_claim"]) % P
    fin2, r2 = sc_verify(prf["msgs2"], claim2, tr, "stage2")
    if fin2 is None:
        return False, "stage 2 round"
    eqrv = eq_table(rv)
    mbind = [0] * SIZE
    for u in range(N_A):
        for ai in range(DF):
            mbind[pi(u, ai)] = pow(eta, ai + 1, P) * eqrv[u] % P
    eqbin = [eqrv[x] if x in IBIN else 0 for x in range(SIZE)]
    mt, ub, mb = mle(m_tau, r2), mle(ubar, r2), mle(mbind, r2)
    er, eb = mle(eqrv, r2), mle(eqbin, r2)
    vw = prf["vw"]
    if mode in ("reduced_target", "unreduced_target"):
        ub = 0
    if conv == "N" and mode not in ("shift_whole_linear",):
        val = mt * (vw - ub) + mb * vw
    else:
        val = (mt + mb) * (vw - ub)
    val += (gamma * er + zeta_bin * eb) * vw * (vw + 1)
    if val % P != fin2:
        return False, "stage 2 final (125)+(93)"
    if mle(prf["w"], r2) != vw:
        return False, "opening of w at r_2"
    return True, "accepted"


def realization_identity(pub):
    """Sum_x m(x) u(x) = -(sum_r tau_r (A o)_r(alpha) + tau_fold (a^T o)(alpha)) with reduced products (R9, U3)."""
    g = random.Random(7)
    red = unred = 0
    trials = 20
    for _ in range(trials):
        alpha = g.randrange(P)
        tau = [g.randrange(P) for _ in range(NROW_A + 3)]
        cs = [[g.choice([-1, 0, 1]) for _ in range(D)] for _ in range(NB)]
        o = [g.randrange(W_LO, W_HI + 1) for _ in range(N_A)]
        m, _, ubar = relation_weights(pub, alpha, tau, cs, [0] * (NB * NROW_A * D), [0] * (NB * D), [0] * D,
                                      [0] * D, o)
        lhs = sum(x * y for x, y in zip(m, ubar)) % P
        red += lhs == (-offset_target(pub, alpha, tau, o, True)) % P
        unred += lhs == (-offset_target(pub, alpha, tau, o, False)) % P
    check(red == trials, f"realization (b) identity with reduced kernels: {red}/{trials}")
    check(unred == 0, f"the same identity with unreduced A(alpha) o(alpha) fails: {trials - unred}/{trials}")


def secret(seed):
    g = random.Random(10_000 + seed)
    return [[[g.randrange(-4, 4) for _ in range(D)] for _ in range(NA_EL)] for _ in range(NB)]


def main():
    print(f"P = {P}, D = {D}, response base {B_RESP} x {DF}, y window [{Y_LO}, {Y_HI}], offsets [{W_LO}, {W_HI}]")
    print(f"B'_0 = {BP0}, B'_1 = {BP1}, block {BLOCK}, witness {NW} cells padded to 2^{MU}")
    check(BLOCK * BP0 * BP0 < P // 2, "(87') holds for the toy block")
    runs = 20
    pub = setup(1)
    acc = {"N": 0, "S": 0}
    old_bound_rejects = 0
    rejected_attempts = 0
    fallback_proofs = fallback_accepted = 0
    for seed in range(runs):
        s = secret(seed)
        for conv in ("N", "S"):
            prf = prove(pub, s, conv)
            ok, why = verify(pub, prf, conv)
            acc[conv] += ok
            if not ok:
                print(f"   seed {seed} conv {conv}: rejected at {why}")
            if conv == "N":
                rejected_attempts += prf["rejected"]
                ok_old, _ = verify(pub, prf, conv, mode="old_claim_bound")
                old_bound_rejects += not ok_old
                if prf["fallbacks"]:
                    fallback_proofs += 1
                    fallback_accepted += ok
    check(acc["N"] == runs, f"convention N: {acc['N']}/{runs} honest proofs accepted")
    check(acc["S"] == runs, f"convention S: {acc['S']}/{runs} honest proofs accepted")
    print(f"   honest attempts rejected by admission before the kept one: {rejected_attempts} over {runs} runs")
    check(fallback_proofs > 0 and fallback_accepted == fallback_proofs,
          f"capped Z_q sampler: {fallback_proofs}/{runs} honest proofs used the 8-word fallback at least once "
          f"(word rejection rate about 1/2 at P = 2^31 - 1); all {fallback_accepted} accepted")
    check(old_bound_rejects > 0,
          f"unshifted per-claim bound block*(b/2)^2 rejects {old_bound_rejects}/{runs} honest proofs (R7 needed)")

    def count(conv_p, conv_v, mode, label, bug=None, seeds=range(runs), cap=CAP):
        rej = 0
        n = 0
        reasons = set()
        for seed in seeds:
            try:
                prf = prove(pub, secret(seed), conv_p, bug=bug, cap=cap)
            except RuntimeError:
                continue
            n += 1
            ok, why = verify(pub, prf, conv_v, mode, cap=cap)
            rej += not ok
            reasons.add(why)
        check(n > 0 and rej == n, f"{label}: rejected {rej}/{n} ({', '.join(sorted(reasons))})")

    count("N", "N", "shift_whole_linear", "G3 mix: prover N, verifier shifts the whole linear term")
    count("S", "N", "prover_S_verifier_N", "G3 mix: prover sends shifted evaluation, verifier subtracts o~ again")
    count("N", "N", "leaf_without_offset", "leaf reads z~_0(r_v) without subtracting o~(r_v)")
    count("N", "N", "no_offset", "verifier reads z = G y^ (offset forgotten)")
    realization_identity(pub)
    ra = 0
    for seed in range(runs):
        ok, _ = verify(pub, prove(pub, secret(seed), "N", real="a"), "N", mode="reduced_target")
        ra += ok
    check(ra == runs, f"realization (a), explicit reduced target: {ra}/{runs} honest proofs accepted")

    def count_a(label):
        rej = sum(not verify(pub, prove(pub, secret(sd), "N", real="a"), "N", mode="unreduced_target")[0]
                  for sd in range(runs))
        check(rej == runs, f"{label}: rejected {rej}/{runs}")

    count_a("realization (a) with the unreduced target A(alpha) o(alpha) on the quotient-free route")
    count("N", "N", "spec", "admission on z with the final carry dropped (R8 hazard; cap lifted to 10^6 on both sides)",
          bug="admit_z_drop_carry", cap=10**6)
    count("N", "N", "spec", "a flipped in-alphabet t^ digit (sanity: the rows are not vacuous)", bug="flip_that")
    with_rej = [sd for sd in range(runs) if prove(pub, secret(sd), "N")["rejected"] > 0]
    count("N", "N", "spec", "prover that absorbs its rejected nonces (no detached preview)", bug="absorb_rejected",
          seeds=with_rej)
    count("N", "N", "spec", "commit installs the preview's sponge but not its digest d", bug="commit_sponge_only")
    rej = n = 0
    reasons = set()
    for seed in range(runs):
        prf = prove(pub, secret(seed), "N", bug="digest_every_pow_candidate")
        if prf["pow"] == 0:
            continue
        n += 1
        ok, why = verify(pub, prf, "N")
        rej += not ok
        reasons.add(why)
    check(n > 0 and rej == n, f"prover digest absorbs every proof-of-work candidate, not only the accepted one: "
                              f"rejected {rej}/{n} with a nonzero kept counter ({', '.join(sorted(reasons))})")
    print("\nall checks passed" if not FAILS else f"\n{len(FAILS)} FAILED")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
