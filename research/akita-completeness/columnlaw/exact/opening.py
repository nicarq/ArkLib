"""Centres and deviation moments of the 240 partial-opening digit cells, without the cap 64.

    opening(dirpath, name) -> 240 integer tuples (c, e1, m2, m3, m4), column j = 8b + plane
    alternatives(dirpath, name) -> 240 pairs (new, old) of such tuples
    python3 opening.py DIR NAME...  -> TSV of old and new means per history

Each tuple is rounded outward and holds for every fixed pre-point input S_2 (no witness law):
the opening energy A_j satisfies A_j <= c + D_j (equality for the new tuple) with
|E D_j| <= e1, E D_j^2 <= m2, |E D_j^3| <= m3, E D_j^4 <= m4 under the actual law of the
shared point rho. Labels: PROVED HERE, EXACT COMPUTATION (integer or rational arithmetic;
Psi2 alone comes from a 16-term floating transform with an added margin).

Notation (excess/argument.md). q = 2^32-99, w_i = 1 if 4 | i else 2, d_j the balanced digit
of the canonical representative. For one block, E = s0 + v with v in the row space V of the
4092 x 128 matrix M with rows e_k(s_h - s0). P is the archived pivot set, C the zero columns,
R the rest.

1. Linear forms (EXACT COMPUTATION, `forms`). Every row of M is checked to equal
   M[:, P] @ B mod q, with B the reduced labelled rows. So P is a column basis of M, and for
   every i, E_i = s0_i + l_i . (E_P - s0_P) with l_i = B[:, i]; l_i = 0 exactly on C.

2. Classes (PROVED HERE). Call i, i' parallel if l_i' = lam l_i. A class c with normalized
   form L_c has X_c = L_c . (E_P - s0_P), and its members satisfy E_i = lam_i E_rep + delta_i.
   Put g = d_j^2 - mu_j with mu_j the exact mean of d_j^2 over F_q, and G_c = sum_{i in c}
   w_i g(E_i), a function of X_c. Then exactly
       A_j = sum_C w_i d_j(s0_i)^2 + mu_j sum_{P u R} w_i + D',   D' = sum_c G_c.

3. One class, uniform reference (PROVED HERE, EXACT COMPUTATION). Let Z be uniform on F_q^P
   and X_c = L_c . Z. Forms of rank k give a uniform vector on F_q^k, so E G_c = 0, E D' = 0
   and distinct classes are pairwise independent. For two members with E_k = lam E_i + delta,
   delta = 0, E g(E_i) g(E_k) = S_j(lam)/q - mu_j^2 with S_j(lam) = sum_{y in F_q} d_j(y)^2
   d_j(lam y)^2, enumerated exactly by opening_pairs.c into opening_pairs.tsv (lam = 1 is
   checked against the digit law, lam and 1/lam against each other). Any other pair is
   bounded by var_j (Cauchy-Schwarz). This gives s_c^2 >= E G_c^2, exact when every pair is
   tabulated. Minkowski gives E G_c^4 <= W_c^4 E g^4 and E|G_c|^3 <= W_c^3 E|g|^3, with
   W_c = sum w_i; Hoelder gives E|G_c|^3 <= s_c W_c^2 sqrt(E g^4). If all members equal
   E_rep (an identical class), E G_c^3 = W_c^3 E g^3. For t != 0, |Ghat_c(t)| <= M_c = W_c Gmax,
   and H_c = G_c^2 - E G_c^2 has |Hhat_c(t)| <= h_c = sum_{i,k} w_i w_k (Psi2 if E_i = E_k
   else var_j), since g(E_i)^2 is a dilated g^2 and |(f g)^(t)| <= ||f||_2 ||g||_2.

4. Several classes (PROVED HERE). Expand E D'^4 over ordered class 4-tuples.
   * {a,a,a,a}: E G_a^4.  {a,a,b,b}: E G_a^2 E G_b^2 = s_a^2 s_b^2.  {a,a,a,b}: 0.
   * {a,a,b,c}: 0 if rank 3. If coplanar, X_c = alpha X_a + beta X_b with alpha beta != 0, so
     (X_a, X_b) and (X_a, X_c) are uniform pairs: Cauchy-Schwarz on (G_a G_b)(G_a G_c) gives
     s_a^2 s_b s_c. Also E G_a^2 G_b G_c = E H_a G_b G_c = sum_{s != 0} Hhat_a Ghat_b Ghat_c
     over the relation line, at most h_a s_b s_c (Cauchy-Schwarz and Parseval).
   * {a,b,c,d} distinct: rank 4 gives 0. Rank 3 with a zero coefficient in the unique relation
     leaves one form outside the span of the others, so its factor has mean 0. Rank 3 with all
     coefficients mu_k nonzero (a circuit): E = sum_{s != 0} prod_k Ghat_k(s mu_k), at most
     M_a M_b s_c s_d for any split, and at most s_a s_b s_c s_d (Cauchy-Schwarz on
     (G_a G_b)(G_c G_d), each pair uniform). Rank 2: s_a s_b s_c s_d by the same pairing.
   So, with sums over coplanar triples, coplanar 4-sets and circuits,
     E D'^4 <= sum_c W_c^4 E g^4 + 3 sum_{a != b} s_a^2 s_b^2
              + 12 sum_{abc} [min(s_a^2, h_a) s_b s_c + two rotations]
              + 24 sum_{abcd coplanar} s_a s_b s_c s_d + 24 sum_{circuits} min(above),
     E D'^2 <= sum_c s_c^2, and for the cube ({a,a,b}: 0, coplanar {a,b,c}: at most
     s_a s_b s_c and M_a s_b s_c) |E D'^3| <= sum_c |E G_c^3| + 6 sum_{abc} min(...).
     Also |E D'^3| <= sqrt(E D'^2 E D'^4).
   Planes and circuits are enumerated exactly mod q (`structure`): for each class pair a < b
   every other form is reduced modulo span(L_a, L_b); zero residues are the plane, and two
   classes c, d > b with parallel nonzero residues give the rank-3 set {a, b, c, d}, a circuit
   iff neither {a, c, d} nor {b, c, d} is coplanar. Each circuit is found once, from its two
   smallest members. A block without R has unit-vector forms: singletons, no planes or circuits.

5. Actual law (PROVED HERE). D'^k as a function of E_P has Fourier mass at most
   (W 1200)^k, W = sum_{P u R} w_i <= 224: g has the archive's mass bound 1200 (digit_bound.py,
   only its zero coefficient changes with the centre), each g(s0_i + l_i . z) has the same
   nonzero coefficients on the line of l_i, and mass is submultiplicative. The shared-point
   comparison (excess/argument.md) moves each moment by at most 9/q^4 (1200 W)^k.

6. Gmax and Psi2 (PROVED HERE). For u != 0 and any function f(d_j) of period p = 16h,
   h = 16^j, q fhat(u) sums f over the q canonical integers z times e(-uz/q). Expanding f in
   its p-periodic series, |fhat(u)| <= sum_k |fper_k| |K_k| with |K_k| = |sin(99 pi k/p)| /
   (q |sin(pi(k/p - u/q))|) <= 1. For f on 16 digit values with 16-point coefficients
   psi_r, |fper_k| = |psi_r| |sin(pi k/16)| / (h |sin(pi k/p)|) <= |psi_r| for r = k mod 16,
   since h sin(pi x/h) >= sin(pi x) and k -> p - k is symmetric. Take k0 nearest to pu/q;
   its term is at most max |psi_r|. For k = k0 + r', 0 < |r'| <= p/2, the distance is at
   least (|r'| - 1/2)/p, |sin(99x)| <= 99 |sin x| bounds |fper_k| |sin(99 pi k/p)| by
   99 max|psi_r| / h, and sin(pi d) >= 2d; the sum is at most max|psi_r| 1584 (2 + ln p)/q.
   For g, psi_r = 1/(2 sin^2(pi r/16)) (second difference, excess/argument.md), so
   Gmax = 1/(2 sin^2(pi/16)) (1 + 1584 * 24.4/q), sin(pi/16) >= y - y^3/6, y = 3.141592653/16.
   For g^2, the 16-point coefficients at r != 0 are those of ((a-8)^2 - 43/2)^2 plus
   2 (43/2 - mu_j) psi_r; Psi2 bounds them by a 16-term floating DFT plus 1e-3, plus 1e-4.
   Throughout, the maximum of |psi_r| is over r = 1..15: for u != 0 the k = 0 kernel vanishes, and
   for 16 | k, k != 0, the periodic coefficient vanishes, so psi_0 never enters.

7. Integer centre (PROVED HERE). c = ceil(c_exact), D = D' - delta with delta = c - c_exact
   in [0, 1). The binomial expansion bounds the moments of D from those of D'.

The old alternative is residue/condition.py opening_inputs: R priced at 64, D over P only,
with n = ceil(1513/4 sum_P w^2) + 1 and |E D| <= .001, E D^2 <= n, |E D^3| <= 2 n sqrt n,
E D^4 <= 4 n^2 (powers/argument.md). opening() keeps it when c + m4^(1/4) is smaller.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
Q = 4294967197
N = 128
WEIGHT = [1 if i % 4 == 0 else 2 for i in range(N)]
BIAS = F(9, Q**4)
MASS = 1200
SCALE = 10**6


def up(x):
    return -(-x.numerator//x.denominator)


def sqrt_up(x):
    return F(isqrt(up(x*SCALE*SCALE))+1, SCALE)


def balanced(x):
    out = []
    for _ in range(8):
        a = (x+8) % 16-8
        out.append(a)
        x = (x-a)//16
    assert x == 0
    return out


@lru_cache(None)
def law(j):
    """Exact count of each balanced digit value of plane j over the canonical representatives."""
    count = {a: 2**28 for a in range(-8, 8)}
    for v in range(99):
        count[(v//16**j) % 16-8] -= 1
    assert sum(count.values()) == Q
    return count


@lru_cache(None)
def digit(j):
    """(mu, var, E g^3, E|g|^3, E g^4) for g = d_j^2 - mu over uniform F_q."""
    count = law(j)
    mu = F(sum(n*a*a for a, n in count.items()), Q)

    def moment(k, f=lambda x: x):
        return F(sum(n*f((a*a-mu)**k) for a, n in count.items()), Q)
    return mu, moment(2), moment(3), moment(3, abs), moment(4)


def spectral_constants():
    y = F(3141592653, 10**9)/16
    s = y-y**3/6
    tail = 1+F(1584*244, 10*Q)
    a = np.arange(16)
    square = ((a-8)**2-21.5)**2
    top = max(abs((square*np.exp(-2j*np.pi*a*r/16)).sum())/16 for r in range(1, 16))
    assert all(abs(digit(j)[0]-F(43, 2)) < F(1, 10**6) for j in range(8))
    return 1/(2*s*s)*tail, (F(up(F(top)*SCALE), SCALE)+F(1, 10**3)+F(1, 10**4))*tail


GMAX, PSI2 = spectral_constants()


@lru_cache(None)
def pairs():
    """lam -> [S_0..S_7], S_j(lam) = sum_y d_j(y)^2 d_j(lam y)^2 (opening_pairs.c)."""
    table = {}
    for line in (HERE/"opening_pairs.tsv").read_text().splitlines():
        lam, *s = map(int, line.split())
        table[lam] = s
    assert table[1] == [sum(n*a**4 for a, n in law(j).items()) for j in range(8)]
    for lam, s in table.items():
        assert table.get(pow(lam, Q-2, Q), s) == s
    return table


def covariance(j, lam):
    """E g(Y) g(lam Y) for Y uniform on F_q, or None if lam is not tabulated."""
    s = pairs().get(lam)
    return None if s is None else F(s[j], Q)-digit(j)[0]**2


def transformed(rows, k):
    """Coefficients of e_k * row in Z[X]/(X^128+1) for each row, e_k = X^{16k} + X^{-16k} for k > 0."""
    if k == 0:
        return rows.copy()
    idx = np.arange(N)
    lo, hi = idx-16*k, idx+16*k
    return (np.where(lo < 0, -rows[..., lo % N], rows[..., lo % N])
            + np.where(hi >= N, -rows[..., hi % N], rows[..., hi % N]))


def mulmod(a, b):
    return (a.astype(np.uint64)*b.astype(np.uint64)) % np.uint64(Q)


def invmod(a):
    a = a.astype(np.uint64)
    out = np.ones_like(a)
    e = Q-2
    while e:
        if e & 1:
            out = mulmod(out, a)
        a = mulmod(a, a)
        e >>= 1
    return out


def forms(block, mask, labels):
    """i -> form over P with E_i - s0_i = form . (E_P - s0_P); checked against all 4092 rows of M."""
    full = np.stack([transformed(block[1:], k)-transformed(block[:1], k) for k in range(4)], axis=1).reshape(-1, N)
    assert np.abs(full).max() <= 64
    piv = [i for i, c in enumerate(mask) if c == "P"]
    q = np.uint64(Q)
    rows = (full[[v-4 for v in labels]] % Q).astype(np.uint64)
    for c, p in enumerate(piv):
        r = c+int(np.flatnonzero(rows[c:, p])[0])
        rows[[c, r]] = rows[[r, c]]
        rows[c] = mulmod(rows[c], invmod(rows[c, p:p+1]))
        f = rows[:, p].copy()
        f[c] = 0
        rows = (rows+q-mulmod(f[:, None], rows[c][None, :])) % q
    basis = rows.astype(np.int64)
    assert np.array_equal(basis[:, piv], np.eye(len(piv), dtype=np.int64))
    assert np.array_equal((full[:, piv] @ basis) % Q, full % Q), "P is not a column basis"
    for i, c in enumerate(mask):
        assert (c == "C") == (not basis[:, i].any()), (i, c)
    return {i: basis[:, i] for i in range(N) if mask[i] != "C"}


def classes(fm, s0):
    """[(normalized form, members)], member (i, lam, delta) with E_i = lam E_rep + delta mod q."""
    groups = {}
    for i, v in fm.items():
        lead = int(v[np.flatnonzero(v)[0]])
        key = tuple(int(x)*pow(lead, Q-2, Q) % Q for x in v)
        groups.setdefault(key, []).append((i, lead))
    out = []
    for key, mem in groups.items():
        rep, l0 = mem[0]
        members = []
        for i, l in mem:
            lam = l*pow(l0, Q-2, Q) % Q
            members.append((i, lam, (int(s0[i])-lam*int(s0[rep])) % Q))
        out.append((np.array(key, dtype=np.uint64), members))
    return out


def structure(reps):
    """Maximal coplanar class sets (size >= 3) and rank-3 circuits, exactly mod q."""
    F_ = np.array(reps, dtype=np.uint64)
    n, q = len(F_), np.uint64(Q)
    planes, found = set(), []
    for a in range(n):
        p1 = int(np.flatnonzero(F_[a])[0])
        A = mulmod(F_[a], invmod(F_[a][p1:p1+1]))
        for b in range(a+1, n):
            Bv = (F_[b]+q-mulmod(A, F_[b][p1:p1+1])) % q
            p2 = int(np.flatnonzero(Bv)[0])
            Bv = mulmod(Bv, invmod(Bv[p2:p2+1]))
            Av = (A+q-mulmod(Bv, A[p2:p2+1])) % q
            R = (F_+q-mulmod(F_[:, p1:p1+1], Av[None, :])) % q
            R = (R+q-mulmod(F_[:, p2:p2+1], Bv[None, :])) % q
            nz = R != 0
            zero = ~nz.any(axis=1)
            assert zero[a] and zero[b]
            plane = np.flatnonzero(zero)
            if len(plane) >= 3 and plane[0] == a and plane[1] == b:
                planes.add(tuple(int(x) for x in plane))
            rest = [c for c in range(b+1, n) if not zero[c]]
            if len(rest) < 2:
                continue
            sub = R[rest]
            lead = np.argmax(nz[rest], axis=1)
            norm = mulmod(sub, invmod(sub[np.arange(len(rest)), lead])[:, None])
            seen = {}
            for c, row in zip(rest, norm):
                seen.setdefault(row.tobytes(), []).append(c)
            for grp in seen.values():
                found.extend((a, b, c, d) for c, d in combinations(grp, 2))
    coplanar = {t for p in planes for t in combinations(p, 3)}
    assert len(coplanar) == sum(len(p)*(len(p)-1)*(len(p)-2)//6 for p in planes), "planes overlap in a triple"
    circuits = [t for t in found if (t[0], t[2], t[3]) not in coplanar and (t[1], t[2], t[3]) not in coplanar]
    return sorted(planes), circuits


def geometry(block, mask, labels):
    """(class member lists, planes, circuits) of one block, or None for a constant block."""
    if "P" not in mask:
        assert "R" not in mask
        return None
    cl = classes(forms(block, mask, labels), block[0])
    planes, circuits = structure([k for k, _ in cl]) if "R" in mask else ([], [])
    return [m for _, m in cl], planes, circuits


def class_bounds(members, j):
    """(W, s^2 >= E G^2, h >= max |Hhat|, bound on |E G^3|, bound on E G^4) for one class."""
    mu, var, e3, a3, k4 = digit(j)
    W = sum(WEIGHT[i] for i, _, _ in members)
    s2 = h = 0
    for (i, li, di), (k, lk, dk) in product(members, repeat=2):
        lam = lk*pow(li, Q-2, Q) % Q
        delta = (dk-lam*di) % Q
        cov = covariance(j, lam) if delta == 0 else None
        s2 += WEIGHT[i]*WEIGHT[k]*(var if cov is None else cov)
        h += WEIGHT[i]*WEIGHT[k]*(PSI2 if (lam, delta) == (1, 0) else var)
    identical = all((lam, delta) == (1, 0) for _, lam, delta in members)
    cube = W**3*abs(e3) if identical else min(W**3*a3, sqrt_up(s2)*W*W*sqrt_up(k4))
    return W, s2, h, cube, W**4*k4


def moments(geo, j):
    """Bounds (m2, m3, m4) on the moments of D' for plane j under the uniform reference."""
    members, planes, circuits = geo
    cb = [class_bounds(m, j) for m in members]
    s = [sqrt_up(c[1]) for c in cb]
    M = [c[0]*GMAX for c in cb]
    m2 = sum(c[1] for c in cb)
    m4 = sum(c[4] for c in cb)+3*(m2*m2-sum(c[1]**2 for c in cb))
    m3 = sum(c[3] for c in cb)
    for p in planes:
        for t in combinations(p, 3):
            for a in t:
                b, c = (x for x in t if x != a)
                m4 += 12*min(cb[a][1], cb[a][2])*s[b]*s[c]
            m3 += 6*min([prod(s[x] for x in t)]+[M[a]*prod(s[x] for x in t if x != a) for a in t])
        for t in combinations(p, 4):
            m4 += 24*prod(s[x] for x in t)
    for t in circuits:
        options = [prod(s[x] for x in t)]
        for pair in combinations(t, 2):
            options.append(prod(M[x] for x in pair)*prod(s[x] for x in t if x not in pair))
        m4 += 24*min(options)
    return m2, min(m3, sqrt_up(m2*m4)), m4


def shifted(c_exact, e1, m2, m3, m4):
    """Integer tuple for D = D' - delta, c = ceil(c_exact), from moment bounds of D'."""
    c = up(c_exact)
    t = c-c_exact
    n2 = m2+2*t*e1+t*t
    n3 = m3+3*t*m2+3*t*t*e1+t**3
    n4 = m4+4*t*m3+6*t*t*m2+4*t**3*e1+t**4
    return c, up(t+e1), up(n2), up(min(n3, sqrt_up(n2*n4))), up(n4)


def new_tuple(fixed, geo, j):
    """(c, e1, m2, m3, m4) for column plane j given the exact fixed energy and block geometry."""
    if geo is None:
        return (fixed, 0, 0, 0, 0)
    weight = sum(WEIGHT[i] for m in geo[0] for i, _, _ in m)
    m2, m3, m4 = moments(geo, j)
    bias = [BIAS*(MASS*weight)**k for k in range(5)]
    return shifted(fixed+digit(j)[0]*weight, bias[1], m2+bias[2], m3+bias[3], m4+bias[4])


def old_tuple(block, mask, j):
    """residue/condition.py opening_inputs with the powers/argument.md moments."""
    digits = [balanced(int(x)) for x in block[0]]
    charge = sum(w*(43 if k == "P" else 128 if k == "R" else 2*v[j]**2) for w, k, v in zip(WEIGHT, mask, digits))
    size = sum(w*w for w, k in zip(WEIGHT, mask) if k == "P")
    n = up(F(1513*size, 4))+1 if size else 0
    return (up(F(charge, 2)), 1 if n else 0, n, up(2*n*sqrt_up(F(n))), 4*n*n)


def read(dirpath, name):
    raw = np.fromfile(Path(dirpath)/f"{name}.source", dtype=np.int8).reshape(30, 1024, N).astype(np.int64)
    rows = (Path(dirpath)/f"{name}.basis").read_text().splitlines()
    assert len(rows) == 30
    for b, line in enumerate(rows):
        mask, *labels = line.split()
        yield b, raw[b], mask, list(map(int, labels))


def alternatives(dirpath, name, geos=None):
    out = []
    for b, block, mask, labels in read(dirpath, name):
        geo = geometry(block, mask, labels)
        if geos is not None:
            geos.append(geo)
        for j in range(8):
            fixed = sum(w*balanced(int(x))[j]**2 for w, x, k in zip(WEIGHT, block[0], mask) if k == "C")
            out.append((new_tuple(fixed, geo, j), old_tuple(block, mask, j)))
    assert len(out) == 240
    return out


def choose(new, old):
    return old if old[0]+old[4]**.25 < new[0]+new[4]**.25 else new


def opening(dirpath, name):
    return [choose(new, old) for new, old in alternatives(dirpath, name)]


def summary(dirpath, name):
    geos = []
    alt = alternatives(dirpath, name, geos)
    rblocks = [b for b, line in enumerate(Path(dirpath, name+".basis").read_text().splitlines()) if "R" in line.split()[0]]
    affected = [8*b+j for b in rblocks for j in range(8)]
    kept_old = sum(1 for new, old in alt if choose(new, old) is old)

    def mean(cols, k, which):
        return sum(alt[j][which][k] for j in cols)/len(cols) if cols else 0.0

    def mean4(cols, which):
        return sum(alt[j][which][4]**.25 for j in cols)/len(cols) if cols else 0.0

    def shape(b):
        members, planes, circuits = geos[b]
        triples = sum(len(p)*(len(p)-1)*(len(p)-2)//6 for p in planes)
        return f"b{b}:{len(members)}cl/{len(planes)}pl/{triples}tr/{len(circuits)}ci"
    return [name, len(rblocks), len(affected),
            f"{mean(affected, 0, 1):.0f}", f"{mean(affected, 0, 0):.0f}",
            f"{mean(affected, 2, 1):.0f}", f"{mean(affected, 2, 0):.0f}",
            f"{mean4(affected, 1):.0f}", f"{mean4(affected, 0):.0f}",
            f"{mean(range(240), 0, 1)-mean(range(240), 0, 0):.1f}",
            f"{mean4(range(240), 1):.1f}", f"{mean4(range(240), 0):.1f}", kept_old,
            ";".join(map(shape, rblocks)) or "-"]


HEADER = ["history", "R_blocks", "affected_columns", "old_c", "new_c", "old_m2", "new_m2",
          "old_m4_root", "new_m4_root", "c_drop_all240", "old_m4_root_all240", "new_m4_root_all240",
          "old_kept", "geometry"]

if __name__ == "__main__":
    print(*HEADER, sep="\t")
    d = sys.argv[1]
    for name in sys.argv[2:]:
        print(*summary(d, name), sep="\t", flush=True)
