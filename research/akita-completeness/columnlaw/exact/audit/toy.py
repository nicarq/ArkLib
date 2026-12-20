"""Toy brute-force audit of columnlaw/exact/opening.py steps 2-4 (uniform reference).
Enumerates z in F_q^n exactly; compares exact moments and every term class of the expansion with
 (A) the draft's own functions (classes, structure, class_bounds, moments) monkeypatched to the toy field,
 (B) an independent re-implementation of the docstring formula with brute-force ranks."""
import importlib.util, itertools, math, sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import numpy as np

DRAFT = Path(__file__).resolve().parents[1] / "opening.py"
spec = importlib.util.spec_from_file_location("opening_cert", DRAFT)
op = importlib.util.module_from_spec(spec); spec.loader.exec_module(op)

def digits_table(B, J, c):
    half = B//2; m = (B**J-1)//(B-1); q = B**J-c
    tab = np.zeros((J, q), dtype=np.int64)
    for y in range(q):
        x = y if y <= (half-1)*m else y-q
        for j in range(J):
            a = (x+half) % B-half
            tab[j, y] = a; x = (x-a)//B
        assert x == 0
    return q, tab

def rank(vs, q):
    rows = [list(map(int, v)) for v in vs]; r = 0
    for col in range(len(rows[0])):
        piv = next((t for t in range(r, len(rows)) if rows[t][col] % q), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][col], q-2, q)
        for t in range(len(rows)):
            if t != r and rows[t][col] % q:
                f = rows[t][col]*inv % q
                rows[t] = [(a-f*b) % q for a, b in zip(rows[t], rows[r])]
        r += 1
    return r

def isum(arr):
    """exact integer sum of an int64 array whose total may overflow"""
    return sum(int(x) for x in np.add.reduceat(arr.ravel(), np.arange(0, arr.size, 4096)))

def trial(B, J, c, n, seed, extra, log):
    rng = np.random.default_rng(seed)
    q, dtab = digits_table(B, J, c)
    lam_tab = sorted({1, 2, q-1, (q+1)//2, 3 % q})
    lam_untab = [x for x in range(2, q-1) if x not in lam_tab and pow(x, q-2, q) not in lam_tab]
    # ---- coordinates: (form, weight, s0 spec)
    e = np.eye(n, dtype=np.int64)
    coords = [(e[k].copy(), None) for k in range(n)]                    # pivots
    def par(base, lam, zero_delta): coords.append(((base*lam) % q, ("par", len(base_ids), lam, zero_delta)));
    base_ids = []
    specs = []   # (form, parent index or None, lam, zero_delta)
    forms = [e[k].copy() for k in range(n)]; parent = [None]*n
    def add(form, par=None, lam=1, zero=True):
        forms.append(np.array(form, dtype=np.int64) % q); parent.append((par, lam, zero) if par is not None else None)
        return len(forms)-1
    add(e[0], 0, 1, True)                                  # identical copy of pivot 0
    add(2*e[0], 0, 2, True)                                # tabulated lam, delta 0
    add((q-1)*e[1], 1, q-1, False)                         # tabulated lam, delta != 0
    add(int(rng.choice(lam_untab))*e[1], 1, None, True)    # untabulated lam, delta 0
    if n >= 3: add(e[2], 2, 1, True)                       # class of pivot 2 is identical
    s12 = add(e[0]+e[1])                                   # coplanar triple with pivots 0,1
    add(e[0]-e[1])                                         # 4 forms in one plane
    add(3*(e[0]+e[1]), s12, 3, bool(rng.integers(2)))      # parallel member of a non-pivot class
    if n >= 3:
        add(e[0]+e[1]+e[2])                                # circuit with pivots 0,1,2; coplanar with s12, e2
        add(e[0]+2*e[1]+3*e[2])
    if n >= 4:
        add(e[0]+e[1]+e[2]+e[3]); add(e[2]-e[3])
    for _ in range(extra):
        add(rng.integers(0, q, size=n) * (rng.random(n) < .7))
    forms = [f for f in forms]
    keep = [i for i, f in enumerate(forms) if f.any()]
    forms = [forms[i] for i in keep]; parent = [parent[i] for i in keep]   # extras may be zero; parents are < n so indices stable for first block
    N = len(forms)
    s0 = rng.integers(0, q, size=N)
    for i, p in enumerate(parent):
        if p is None: continue
        par_i, lam, zero = p
        lam = int(forms[i][np.flatnonzero(forms[i])[0]] * pow(int(forms[par_i][np.flatnonzero(forms[par_i])[0]]), q-2, q) % q)
        s0[i] = (lam*int(s0[par_i]) + (0 if zero else int(rng.integers(1, q)))) % q
    w = rng.integers(1, 3, size=N)
    perm = rng.permutation(N)                               # coordinate order decides class representatives
    forms = [forms[i] for i in perm]; s0 = s0[perm]; w = w[perm]
    # ---- enumerate z
    grids = np.meshgrid(*[np.arange(q, dtype=np.int64)]*n, indexing="ij")
    E = [(int(s0[i]) + sum(int(forms[i][k])*grids[k] for k in range(n))) % q for i in range(N)]
    npts = q**n
    worst = {}
    def note(key, exact, bound):
        if bound == 0:
            assert exact == 0, (key, exact)
            return
        r = F(exact)/F(bound)
        worst[key] = max(worst.get(key, F(0)), r)
        assert r <= 1, (key, float(r), B, J, c, n, seed)
    for j in range(J):
        d2 = dtab[j]**2
        T = int(d2.sum())
        gq = q*d2 - T                                       # q*g, integer
        mu = F(T, q)
        gm = lambda k, f=(lambda x: x): F(sum(f(F(int(v), q)**k) for v in gq), q)
        var, e3, a3, k4 = gm(2), gm(3), gm(3, abs), gm(4)
        # exact pair table
        S = {lam: int((d2 * d2[(lam*np.arange(q)) % q]).sum()) for lam in lam_tab}
        # exact spectral constants of the toy digit (rounded up)
        gf = gq/q
        gh = np.abs(np.fft.fft(gf))/q; g2h = np.abs(np.fft.fft(gf*gf))/q
        gmax = F(math.ceil(gh[1:].max()*1e9)+1, 10**9); psi2 = F(math.ceil(g2h[1:].max()*1e9)+1, 10**9)
        # ---- (A) the draft's functions on the toy
        op.Q = q; op.WEIGHT = [int(x) for x in w]; op.GMAX = gmax; op.PSI2 = psi2
        op.digit = lambda jj: (mu, var, e3, a3, k4)
        op.covariance = lambda jj, lam: (F(S[lam], q)-mu*mu) if lam in S else None
        cl = op.classes({i: forms[i] for i in range(N)}, s0)
        reps = [k for k, _ in cl]; members = [m for _, m in cl]
        planes, circuits = op.structure(reps)
        cbA = [op.class_bounds(m, j) for m in members]
        m2A, m3A, m4A = op.moments((members, planes, circuits), j)
        nc = len(cl)
        # ---- independent structure by direct ranks
        for a, b in combinations(range(nc), 2): assert rank([reps[a], reps[b]], q) == 2
        for k, mem in cl:
            for i, lam, delta in mem:
                assert rank([k, forms[i]], q) == 1
        assert sorted(i for m in members for i, _, _ in m) == list(range(N))
        cop = {t for t in combinations(range(nc), 3) if rank([reps[x] for x in t], q) == 2}
        rk4 = {t: rank([reps[x] for x in t], q) for t in combinations(range(nc), 4)}
        circ = {t for t, r in rk4.items() if r == 3 and not any(s in cop for s in combinations(t, 3))}
        flat = {t for t, r in rk4.items() if r == 2}
        assert cop == {t for p in planes for t in combinations(p, 3)}, "draft planes differ from direct ranks"
        assert circ == set(circuits) and len(circuits) == len(circ), "draft circuits differ from direct ranks"
        assert flat == {t for p in planes for t in combinations(p, 4)}
        # ---- exact class functions (scaled by q)
        G = [sum(int(w[i])*gq[E[i]] for i, _, _ in mem) for mem in members]
        big = max(int(np.abs(g).max()) for g in G)
        exact_ok = big**4 * 4096 < 2**62
        def mean_prod(*idx):                                # numerator of E prod G (scaled q^k * npts)
            p = G[idx[0]].copy()
            for x in idx[1:]: p = p*G[x]
            return isum(p) if exact_ok else float(p.astype(np.float64).sum()) if False else isum_float(idx)
        def isum_float(idx):
            p = G[idx[0]].astype(np.float64)
            for x in idx[1:]: p = p*G[x]
            return p.sum()
        tol = (lambda scale: 0) if exact_ok else (lambda scale: 1e-9*scale)
        def near_zero(x, scale): return abs(x) <= tol(scale)
        s2, hh, cube, g4, M, W = [], [], [], [], [], []
        for a, mem in enumerate(members):
            Wc = sum(int(w[i]) for i, _, _ in mem)
            assert Wc == cbA[a][0]
            eg2 = F(isum(G[a]*G[a]), q*q*npts)
            # independent formula for s2, h (docstring step 3)
            s = h = F(0)
            for (i, _, _), (k, _, _) in itertools.product(mem, repeat=2):
                li = int(forms[i][np.flatnonzero(forms[i])[0]]); lk = int(forms[k][np.flatnonzero(forms[i])[0]])
                lam = lk*pow(li, q-2, q) % q
                delta = (int(s0[k]) - lam*int(s0[i])) % q
                same = lam == 1 and delta == 0
                assert same == bool((E[i] == E[k]).all())
                cov = (F(S[lam], q)-mu*mu) if (delta == 0 and lam in S) else var
                s += int(w[i])*int(w[k])*cov; h += int(w[i])*int(w[k])*(psi2 if same else var)
                exact_cov = F(isum(gq[E[i]]*gq[E[k]]), q*q*npts)
                assert exact_cov <= cov and (not (delta == 0 and lam in S) or exact_cov == cov), ("pair covariance", lam, delta)
            assert s == cbA[a][1] and h == cbA[a][2], "draft class_bounds s2/h differ from docstring formula"
            assert eg2 <= s
            alltab = all((d == 0 and l in S) for _, l, d in [(0, (int(forms[k][np.flatnonzero(forms[i])[0]])*pow(int(forms[i][np.flatnonzero(forms[i])[0]]), q-2, q)) % q, (int(s0[k]) - (int(forms[k][np.flatnonzero(forms[i])[0]])*pow(int(forms[i][np.flatnonzero(forms[i])[0]]), q-2, q)) % q*int(s0[i])) % q) for (i, _, _), (k, _, _) in itertools.product(mem, repeat=2)])
            if alltab: assert eg2 == s, "s2 not exact though all pairs tabulated"
            note("class E G^2 / s^2", eg2, s)
            Gf = G[a].astype(np.float64)/q
            fh = np.abs(np.fft.fftn(Gf))/npts; fh.flat[0] = 0
            note("max|Ghat| / M_c", F(float(fh.max())), Wc*gmax*(1+F(1, 10**7)))
            H = Gf*Gf; fh = np.abs(np.fft.fftn(H))/npts; fh.flat[0] = 0
            note("max|Hhat| / h_c", F(float(fh.max())), h*(1+F(1, 10**7)))
            eg3 = F(isum(G[a]**3), q**3*npts) if big**3*4096 < 2**62 else F(float((Gf**3).mean()))
            eg4 = F(isum(G[a]**4), q**4*npts) if exact_ok else F(float((Gf**4).mean()))
            note("class |E G^3| / cube", abs(eg3), cbA[a][3]*(1+F(1, 10**9)))
            note("class E G^4 / W^4 E g^4", eg4, cbA[a][4]*(1+F(1, 10**9)))
            ident = all(bool((E[i] == E[mem[0][0]]).all()) for i, _, _ in mem)
            cube_doc = Wc**3*abs(e3) if ident else min(Wc**3*a3, F(math.sqrt(float(s)))*Wc*Wc*F(math.sqrt(float(k4))))
            assert abs(float(cube_doc)-float(cbA[a][3])) <= 1e-4*float(cube_doc)+1e-9, "draft cube differs from docstring"
            s2.append(s); hh.append(h); cube.append(cube_doc); g4.append(Wc**4*k4); M.append(Wc*gmax); W.append(Wc)
        sr = [math.sqrt(float(x)) for x in s2]
        Gf = [g.astype(np.float64)/q for g in G]
        mp = lambda *idx: float(np.prod([Gf[x] for x in idx], axis=0).mean())
        scale4 = float(sum(g4))+3*float(sum(s2))**2
        # ---- term classes of the 4th moment
        t_aaaa = sum(mp(a, a, a, a) for a in range(nc))
        t_aabb = 0.0
        for a, b in combinations(range(nc), 2):
            v = mp(a, a, b, b); ea, eb = mp(a, a), mp(b, b)
            assert abs(v-ea*eb) <= 1e-9*max(1, abs(v)), ("aabb not a product", a, b)
            note("aabb / s_a^2 s_b^2", F(v), s2[a]*s2[b]*(1+F(1, 10**9)))
            t_aabb += 6*v
            for x, y in ((a, b), (b, a)):
                assert abs(mp(x, x, x, y)) <= 1e-9*scale4, ("aaab nonzero", x, y)
            assert abs(mp(a, b)) <= 1e-9*max(1, ea*eb)**.5
        t_aabc = bound_aabc = 0.0
        for t in combinations(range(nc), 3):
            for a in t:
                b, c2 = (x for x in t if x != a)
                v = mp(a, a, b, c2)
                if t in cop:
                    bd = min(float(s2[a]), float(hh[a]))*sr[b]*sr[c2]
                    note("aabc coplanar / min(s_a^2,h_a) s_b s_c", F(abs(v)), F(bd)*(1+F(1, 10**7)))
                    note("aabc coplanar / s_a^2 s_b s_c", F(abs(v)), F(float(s2[a])*sr[b]*sr[c2])*(1+F(1, 10**7)))
                    note("aabc coplanar / h_a s_b s_c", F(abs(v)), F(float(hh[a])*sr[b]*sr[c2])*(1+F(1, 10**7)))
                    bound_aabc += 12*bd
                else:
                    assert abs(v) <= 1e-9*scale4, ("aabc rank 3 nonzero", t, a, v)
                t_aabc += 12*v
        t_abcd = bound_abcd = 0.0
        for t, r in rk4.items():
            v = mp(*t)
            if r == 2:
                bd = math.prod(sr[x] for x in t); note("abcd rank 2 / prod s", F(abs(v)), F(bd)*(1+F(1, 10**7))); bound_abcd += 24*bd
            elif t in circ:
                opts = [math.prod(sr[x] for x in t)]
                for pair in combinations(t, 2):
                    opts.append(math.prod(float(M[x]) for x in pair)*math.prod(sr[x] for x in t if x not in pair))
                for o in opts: note("abcd circuit / each option", F(abs(v)), F(o)*(1+F(1, 10**7)))
                bound_abcd += 24*min(opts)
            else:
                assert abs(v) <= 1e-9*scale4, ("abcd expected zero", t, r, v)
            t_abcd += 24*v
        # ---- exact moments of D'
        Dq = sum(G)
        vals, cnt = np.unique(Dq, return_counts=True)
        mom = [F(sum(int(v)**k*int(c2) for v, c2 in zip(vals, cnt)), q**k*npts) for k in range(5)]
        assert mom[1] == 0
        assert abs(float(mom[4])-(t_aaaa+t_aabb+t_aabc+t_abcd)) <= 1e-8*float(mom[4]), "expansion identity fails"
        # ---- (B) docstring bound
        m2B = sum(s2)
        m4B = float(sum(g4))+3*(float(m2B)**2-sum(float(x)**2 for x in s2))+bound_aabc+bound_abcd
        m3B = float(sum(cube))
        t3 = sum(mp(a, a, a) for a in range(nc))
        for t in combinations(range(nc), 3):
            v = mp(*t)
            if t in cop:
                o = min([math.prod(sr[x] for x in t)]+[float(M[a])*math.prod(sr[x] for x in t if x != a) for a in t])
                note("abc coplanar / min", F(abs(v)), F(o)*(1+F(1, 10**7))); m3B += 6*o
            else:
                assert abs(v) <= 1e-9*max(1.0, float(sum(cube))), ("abc rank 3 nonzero", t)
            t3 += 6*v
        assert abs(float(mom[3])-t3) <= 1e-8*max(1.0, float(m3B)), "cube expansion identity fails"
        m3B = min(m3B, math.sqrt(float(m2B)*m4B))
        assert m2A == m2B
        assert abs(float(m4A)-m4B) <= 1e-5*m4B, ("draft m4 differs from docstring formula", float(m4A), m4B)
        assert abs(float(m3A)-m3B) <= 1e-5*m3B+1e-9, ("draft m3 differs from docstring formula", float(m3A), m3B)
        note("E D'^2 / m2", mom[2], m2A); note("|E D'^3| / m3", abs(mom[3]), m3A); note("E D'^4 / m4", mom[4], m4A)
        log.append((B, J, c, n, seed, j, nc, len(cop), len(flat), len(circ), float(mom[2]/m2A), float(abs(mom[3])/m3A), float(mom[4]/m4A)))
    return worst

if __name__ == "__main__":
    total = {}; log = []
    plan = [(4, 2, 3, 3, s, 3) for s in range(40)] + [(4, 2, 3, 4, s, 3) for s in range(40)] + \
           [(4, 2, 5, 4, s, 6) for s in range(20)] + [(4, 3, 3, 3, s, 4) for s in range(12)] + \
           [(4, 3, 3, 4, s, 1) for s in range(1)] + [(16, 2, 5, 3, s, 1) for s in range(1)] + \
           [(4, 2, 3, 2, s, 4) for s in range(20)]
    for B, J, c, n, s, extra in plan:
        wst = trial(B, J, c, n, 1000+s, extra, log)
        for k, v in wst.items(): total[k] = max(total.get(k, 0), float(v))
        print("done", B, J, c, n, s, flush=True)
    print("trials", len(plan), "plane-instances", len(log))
    print("B J c n seed j classes coplanar_triples flat4 circuits  ED2/m2 |ED3|/m3 ED4/m4")
    for r in log[::max(1, len(log)//40)]: print(*r[:10], *(f"{x:.4f}" for x in r[10:]))
    print("structure totals: coplanar", sum(r[7] for r in log), "flat4", sum(r[8] for r in log), "circuits", sum(r[9] for r in log))
    print("WORST exact/bound ratios (must be <= 1):")
    for k, v in sorted(total.items()): print(f"  {k:45s} {v:.6f}")
    print("max ED4/m4", max(r[12] for r in log), "max |ED3|/m3", max(r[11] for r in log), "max ED2/m2", max(r[10] for r in log))
