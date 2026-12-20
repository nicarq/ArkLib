"""Assemble the certified bound of planes.md from the output of planes.cpp.

Usage: bound.py OUT [u0 ...]
Reads OUT.cert, OUT.gram, OUT.samples. Exact integers: the family
decomposition, inclusion counts, E W and Var W. Floating point with outward
margins: everything that involves the characters of the low plane.
Sample statistics are labelled as measured and are no part of the bound.
"""
import array
import math
import sys
from fractions import Fraction as F
from math import comb

ROWS, N, WEIGHT, COLS = 12, 128, 31, 12 * 128
LIMIT = 1 << 98
D = 512 * 224
NU = F(171, 2)
INFLATE = 1 + 1e-9


def families():
    out, rest, tops, last = [], LIMIT, [], N + 1
    for t in range(WEIGHT, 0, -1):
        if rest == 0:
            break
        n = t - 1
        while n + 1 < last and comb(n + 1, t) <= rest:
            n += 1
        if comb(n, t):
            out.append((t, n, tuple(tops)))
        rest -= comb(n, t)
        tops.append(n)
        last = n
    assert rest == 0
    return out


def counts(fam):
    """Number of supports that contain m, and that contain m and m2."""
    one = [0] * N
    two = [[0] * N for _ in range(N)]
    for t, n, tops in fam:
        kind = [2 if m in tops else (1 if m < n else 0) for m in range(N)]
        c = {(2,): comb(n, t), (1,): comb(n - 1, t - 1),
             (2, 2): comb(n, t), (1, 2): comb(n - 1, t - 1),
             (1, 1): comb(n - 2, t - 2) if t >= 2 else 0}
        for m in range(N):
            if not kind[m]:
                continue
            one[m] += c[(kind[m],)]
            for m2 in range(N):
                if m2 != m and kind[m2]:
                    two[m][m2] += c[tuple(sorted((kind[m], kind[m2])))]
    assert sum(one) == WEIGHT * LIMIT
    assert all(sum(two[m]) == (WEIGHT - 1) * one[m] for m in range(N))
    return one, two


def read_cert(path):
    cert = {}
    for line in open(path):
        key, _, rest = line.partition(" ")
        if key not in ("family", "input", "worst_character"):
            cert[key] = float(rest)
        elif key == "worst_character":
            cert[key] = [float(x) for x in rest.split()]
    return cert


def main():
    out = sys.argv[1]
    levels = [int(x) for x in sys.argv[2:]] or [11500000, 12000000, 12240062, 12500000]
    cert = read_cert(out + ".cert")
    gram = array.array("q")
    gram.frombytes(open(out + ".gram", "rb").read())
    assert len(gram) == COLS * COLS
    fam = families()
    assert len(fam) == int(cert["families"])
    one, two = counts(fam)

    # Exact first and second moment of W = sum_j w_j z_j^2.
    diag = [gram[c * COLS + c] for c in range(COLS)]
    ew = F(sum(one[c % N] * diag[c] for c in range(COLS)), LIMIT)
    trace_var = 0
    chaos = 0
    for a in range(COLS):
        ra, ma = divmod(a, N)
        row = gram[a * COLS:(a + 1) * COLS]
        for c in range(COLS):
            if c == a:
                continue
            rc, mc = divmod(c, N)
            if ra == rc:
                both = two[ma][mc] * LIMIT
                trace_var += (both - one[ma] * one[mc]) * diag[a] * diag[c]
            else:
                both = one[ma] * one[mc]
            chaos += both * row[c] * row[c]
        trace_var += (one[ma] * LIMIT - one[ma] * one[ma]) * diag[a] * diag[a]
    var_w = F(trace_var + 2 * chaos, LIMIT * LIMIT)
    assert var_w >= 0
    sd_w = math.sqrt(float(var_w)) * INFLATE
    e_w = float(ew) * INFLATE

    # Low plane, U = nu D + A + Par/2.
    e_u = cert["EU"]
    var_a = (cert["Vdiag"] + cert["pairSum"] + cert["Phi1"] ** 2) * INFLATE + 1e-3
    sd_a = math.sqrt(var_a) * INFLATE
    e_a = cert["EA"] + 1e-3
    theta = math.sqrt(float(ew) / max(e_u, 1.0)) if e_u > 0 else 1.0
    alpha = 1 + (1 + theta) / 1024
    beta = (1 + 1 / theta) / 1024
    centre = (alpha * (float(NU) * D + e_a + D / 2) + beta * e_w) * INFLATE
    spread = (alpha * sd_a + beta * sd_w) * INFLATE
    # Second branch, for inputs of small energy: U + H <= (257/256) W.
    centre_w = 257 / 256 * e_w
    spread_w = 257 / 256 * sd_w

    print("%s E3 %d" % (out, cert["E3"]))
    print("  exact: E W = %d + %s, sd W = %.0f, E U = %.3f, E H = %.3f, E X = %.3g, E Par = %.6g"
          % (ew // 1, ew % 1, sd_w, e_u, cert["EH"], cert["EX"], cert["EPar"]))
    print("  low plane: Vdiag %.6g pairSum %.6g (largest pair character bound %.3g, above 1e-6: %d) "
          "Phi1^2 %.3g sd A <= %.0f"
          % (cert["Vdiag"], cert["pairSum"], cert["pairMax"], cert["pairLarge"], cert["Phi1"] ** 2, sd_a))
    print("  worst one-coordinate character by frequency 1..16: "
          + " ".join("%.2g" % x for x in cert["worst_character"]))
    print("  certificate: theta %.4f alpha %.6f beta %.6g centre c = %.0f spread %.0f"
          % (theta, alpha, beta, centre, spread))
    print("  small-energy branch: centre %.0f spread %.0f" % (centre_w, spread_w))

    # Samples: all raw proposals. Y = U + H.
    rec = array.array("q")
    rec.frombytes(open(out + ".samples", "rb").read())
    n = len(rec) // 7
    rows = [rec[7 * i:7 * i + 7] for i in range(n)]
    ys = [r[2] + r[3] for r in rows]
    npass = sum(r[0] for r in rows)

    def stats(xs):
        m = sum(xs) / len(xs)
        v = sum((x - m) ** 2 for x in xs) / (len(xs) - 1)
        return m, math.sqrt(v)

    mu, su = stats([r[2] for r in rows])
    mh, sh = stats([r[3] for r in rows])
    mw, sw = stats([r[1] for r in rows])
    my, sy = stats(ys)
    se = lambda s: s / math.sqrt(n)
    print("  measured over %d raw proposals, %d pass (%.2f%%), largest |z| %d"
          % (n, npass, 100 * npass / n, max(r[6] for r in rows)))
    print("    U mean %.0f sd %.0f (exact mean differs by %.1f standard errors)"
          % (mu, su, (mu - e_u) / se(su) if su else 0))
    print("    H mean %.0f sd %.0f (exact mean differs by %.1f standard errors)"
          % (mh, sh, (mh - cert["EH"]) / se(sh) if sh else 0))
    print("    W mean %.0f sd %.0f (exact mean differs by %.1f standard errors, exact sd %.0f)"
          % (mw, sw, (mw - float(ew)) / se(sw) if sw else 0, math.sqrt(float(var_w))))
    m4 = sum((y - my) ** 4 for y in ys) / n
    m6 = sum((y - my) ** 6 for y in ys) / n
    print("    U+H mean %.0f sd %.0f max %d, max over passing %d, fourth root %.0f, sixth root %.0f"
          % (my, sy, max(ys), max([y for y, r in zip(ys, rows) if r[0]] or [0]),
             m4 ** 0.25, m6 ** (1 / 6)))
    print("  u0, certified bound on E[1_pass (U+H-u0)_+], measured value, "
          "what measured fourth and sixth moments would give")
    for u0 in levels:
        truth = sum(max(0, y - u0) for y, r in zip(ys, rows) if r[0]) / n
        cert_bound = spread ** 2 / (4 * (u0 - centre)) if u0 > centre else float("inf")
        if u0 > centre_w:
            cert_bound = min(cert_bound, spread_w ** 2 / (4 * (u0 - centre_w)))
        t = u0 - my
        ideal4 = m4 * 27 / 256 / t ** 3 if t > 0 else float("inf")
        ideal6 = m6 * 3125 / 46656 / t ** 5 if t > 0 else float("inf")
        print("    %d  %.4g  %.4g  %.3g  %.3g" % (u0, cert_bound, truth, ideal4, ideal6))


main()
