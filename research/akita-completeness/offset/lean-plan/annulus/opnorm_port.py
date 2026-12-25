"""Exact integer port of op_norm.rs (Akita 999b59f0): tables, eps_root, decide.

Python integers are unbounded; the Rust code validates that i128 never overflows, so the
values agree.  `>>` on negative Python ints is an arithmetic floor shift, as in Rust.
"""
TRIG_SCALE = 61
TRIG_ONE = 1 << TRIG_SCALE
NTERMS = 12

def fdiv(a, b): return a // b
def cdiv(a, b): return -((-a) // b)
def fshr(x, sh): return x >> sh
def cshr(x, sh): return -((-x) >> sh)
def imul(a, b): return (fshr(a[0] * b[0], TRIG_SCALE), cshr(a[1] * b[1], TRIG_SCALE))

I128_MAX = (1 << 127) - 1

def arctan_inv(x):
    s = 0; x_pow = x; x2 = x * x; count = 0; n = 0
    while True:
        denom = (2 * n + 1) * x_pow
        if denom > I128_MAX: break
        term = TRIG_ONE // denom
        if term == 0: break
        s += term if n % 2 == 0 else -term
        count += 1; n += 1
        nxt = x_pow * x2
        if nxt > I128_MAX: break
        x_pow = nxt
    slack = count + 1
    return (s - slack, s + slack)

def pi_enclosure():
    a5 = arctan_inv(5); a239 = arctan_inv(239)
    return (16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0])

def add_remainder(s, phi2, pw, fact, nf):
    next_pow = imul(pw, phi2)
    rem = cdiv(next_pow[1], fact * nf * (nf + 1))
    return (s[0] - rem, s[1] + rem)

def taylor_cos(phi):
    phi2 = imul(phi, phi); s = (TRIG_ONE, TRIG_ONE); pw = (TRIG_ONE, TRIG_ONE); fact = 1
    for n in range(1, NTERMS + 1):
        pw = imul(pw, phi2); fact = fact * (2 * n - 1) * (2 * n)
        term = (fdiv(pw[0], fact), cdiv(pw[1], fact))
        s = (s[0] - term[1], s[1] - term[0]) if n % 2 == 1 else (s[0] + term[0], s[1] + term[1])
    return add_remainder(s, phi2, pw, fact, 2 * NTERMS + 1)

def taylor_sin(phi):
    phi2 = imul(phi, phi); s = phi; pw = phi; fact = 1
    for n in range(1, NTERMS + 1):
        pw = imul(pw, phi2); fact = fact * (2 * n) * (2 * n + 1)
        term = (fdiv(pw[0], fact), cdiv(pw[1], fact))
        s = (s[0] - term[1], s[1] - term[0]) if n % 2 == 1 else (s[0] + term[0], s[1] + term[1])
    return add_remainder(s, phi2, pw, fact, 2 * NTERMS + 2)

def octant_reduce(t, d):
    t %= 2 * d; cs = 1; ss = 1
    if t > d: t = 2 * d - t; ss = -1
    if t > d // 2: t = d - t; cs = -cs
    swap = t > d // 4
    if swap: t = d // 2 - t
    return t, swap, cs, ss

def apply_sign(v, s): return (-v[1], -v[0]) if s < 0 else v

def downscale_round(v, shift):
    lo = fshr(v[0], shift); hi = cshr(v[1], shift)
    entry = fdiv(lo + hi, 2)
    return entry, max(entry - lo, hi - entry)

def build_tables(d, q):
    pi_lo, pi_hi = pi_enclosure(); shift = TRIG_SCALE - q
    first = []
    for r in range(d // 4 + 1):
        phi = (fdiv(pi_lo * r, d), cdiv(pi_hi * r, d))
        first.append((taylor_cos(phi), taylor_sin(phi)))
    C = [0] * (2 * d); S = [0] * (2 * d); eps = 0
    for t in range(2 * d):
        r, swap, cs, ss = octant_reduce(t, d)
        cp, sp = first[r]
        ca, sa = (sp, cp) if swap else (cp, sp)
        c, ce = downscale_round(apply_sign(ca, cs), shift)
        s, se = downscale_round(apply_sign(sa, ss), shift)
        C[t] = c; S[t] = s; eps = max(eps, ce, se)
    return C, S, eps

class Table:
    def __init__(self, d, q):
        self.d, self.q = d, q
        self.C, self.S, self.eps = build_tables(d, q)

    def accs(self, positions, coeffs):
        d = self.d; out = []
        for k in range(d // 2):
            mult = 2 * k + 1; re = 0; im = 0
            for p, c in zip(positions, coeffs):
                idx = (mult * p) % (2 * d)
                re += c * self.C[idx]; im += c * self.S[idx]
            out.append((re, im))
        return out

    def decide(self, positions, coeffs, t):
        l1 = sum(abs(c) for c in coeffs)
        r = l1 * self.eps
        thr = (t * t) << (2 * self.q)
        ind = False
        for re, im in self.accs(positions, coeffs):
            a, b = abs(re), abs(im)
            upper = a * a + b * b + 2 * r * (a + b) + 2 * r * r
            if upper <= thr: continue
            la, lb = max(a - r, 0), max(b - r, 0)
            if la * la + lb * lb > thr: return "Reject"
            ind = True
        return "Indeterminate" if ind else "Accept"

def act(u, v, positions, coeffs, d):
    """c(X) -> X^v c(X^u) mod X^d + 1, as (positions, coeffs)."""
    P = []; K = []
    for p, c in zip(positions, coeffs):
        m = u * p + v
        P.append(m % d); K.append(c if (m // d) % 2 == 0 else -c)
    return P, K

if __name__ == "__main__":
    for d, q in ((128, 48), (64, 48)):
        T = Table(d, q); C, S = T.C, T.S
        anti = sum(1 for t in range(d) if C[t + d] != -C[t]) + sum(1 for t in range(d) if S[t + d] != -S[t])
        conj = sum(1 for t in range(1, 2 * d) if C[2 * d - t] != C[t]) + sum(1 for t in range(1, 2 * d) if S[2 * d - t] != -S[t])
        quarter = sum(1 for t in range(2 * d) if C[(t + d // 2) % (2 * d)] != -S[t]) + sum(1 for t in range(2 * d) if S[(t + d // 2) % (2 * d)] != C[t])
        print(f"d={d} q={q} eps_root={T.eps}")
        print(f"  entries with T[t+d] != -T[t]: {anti} of {2*d}")
        print(f"  entries breaking conjugate symmetry T[2d-t]: {conj} of {2*(2*d-1)}")
        print(f"  entries breaking quarter-turn symmetry: {quarter} of {4*d}")
        ex = next((t for t in range(d) if C[t + d] != -C[t]), None)
        if ex is not None:
            print(f"  example: C[{ex}]={C[ex]}, C[{ex+d}]={C[ex+d]}, sum={C[ex]+C[ex+d]}")
