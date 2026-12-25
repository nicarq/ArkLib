import sys, json, random
from math import isqrt, log2
sys.path.insert(0, sys.argv[1])
import opnorm_port as P
D = 128
def trig(F):
    """cos, sin of pi*t/128 for t in 0..255 at F fractional bits, by half-angle isqrt with 64 guard bits."""
    G = F + 64; one = 1 << G
    c = 0  # cos(pi/2)
    for _ in range(6):  # pi/2 -> pi/128 after 6 halvings
        c = isqrt(((one + c) * one) // 2)
    c1 = c; s1 = isqrt(one * one - c1 * c1)
    C = [one, c1]; S = [0, s1]
    for t in range(2, 2 * D):
        C.append((2 * c1 * C[-1] >> G) - C[-2]); S.append((2 * c1 * S[-1] >> G) - S[-2])
    return [x >> 64 for x in C], [x >> 64 for x in S]
def spec(pos, co, C, S):
    out = []
    for k in range(D // 2):
        m = 2 * k + 1
        re = sum(c * C[(m * p) % (2 * D)] for p, c in zip(pos, co))
        im = sum(c * S[(m * p) % (2 * D)] for p, c in zip(pos, co))
        out.append(re * re + im * im)
    return out
def autocorr0(pos, co): return sum(c * c for c in co)
F = 640; C, S = trig(F); one2 = 1 << (2 * F)
C2, S2 = trig(900)
# table accuracy: compare 640-bit table to 900-bit table
terr = max(abs((a >> 260) - b) for a, b in zip(C2 + S2, C + S)); print("max 640-bit table error in ulp vs 900-bit:", terr)
T = P.Table(128, 48); print("code eps_root d=128 q=48:", T.eps, " -> code r =", 31 * T.eps, " paper r (eps=4) =", 124)
def paper_decide(pos, co):  # paper H.1/H.3 predicate: r = L*eps with eps=4
    r = 124; thr = 169 << 96
    return all(a*a + b*b + 2*r*(abs(a)+abs(b)) + 2*r*r <= thr for a, b in T.accs(pos, co))
W = json.load(open(sys.argv[1] + "/witness.json"))
ming = None; diff_paper_code = 0
for w in W:
    pos, co = w["positions"], w["coeffs"]
    assert autocorr0(pos, co) == 31
    for v in (w["accepted_at_shift"], w["not_accepted_at_shift"]):
        p2, c2 = P.act(1, v, pos, co, D)
        X = spec(p2, c2, C, S); mx = max(X)
        gap = 169 * one2 - mx
        exact = gap > 0
        code = T.decide(p2, c2, 13)
        pap = paper_decide(p2, c2)
        if (code == "Accept") != pap: diff_paper_code += 1
        g = abs(gap) / one2
        ming = g if ming is None else min(ming, g)
        assert exact, "witness with rho > 13?"
        assert abs(gap) > (1 << (F + 600)), "gap not resolved"
print("47 witnesses x 2 shifts: all have rho < 13 exactly at 640 bits; min (169 - rho^2) =", ming, "= 2^%.2f" % log2(ming))
print("shifts where paper predicate (eps=4) and code predicate (eps_root) disagree:", diff_paper_code, "of", 2 * len(W))

random.seed(1)
Sh = 1800 - 0
C3, S3 = trig(1800)
for trial in range(5):
    pos = random.sample(range(D), 31); co = [random.choice((-1, 1)) for _ in pos]
    X = spec(pos, co, C3, S3); prod = 1 << 3600
    for x in X: prod = (prod * (169 * (1 << 3600) - x)) >> 3600
    q, r = divmod(prod, 1 << 3600); r = min(r, (1 << 3600) - r)
    if r > (1 << 3599): q += 1
    tr = sum(X) * 1000000 // (64 << 3600)
    q = q if r * 2 < (1 << 3600) else q
    print("N_{K+/Q}(169-|c|^2): nearest integer has %d bits (bound 63*log2(792)+7.4=%.1f), |frac| ~ 2^%d, mean X_k = %.6f, min|169-X_k| = 2^%.2f" % (abs(q).bit_length(), 64*log2(792), r.bit_length() - 3600, tr / 1e6, log2(min(abs(169 * (1 << 3600) - x) for x in X) >> 3500) - 100))
