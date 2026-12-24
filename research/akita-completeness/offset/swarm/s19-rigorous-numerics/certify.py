#!/usr/bin/env python3
"""Certified numbers of completeness-final.md: the twelve rows of B, B^256, eps_pow, eps_samp, eps_coll, eps(0).

Usage: python3 -I certify.py > certify.log
Needs up_l3.log, up_l5.log (cert_upward.c) and cert_l3.log, cert_l5.log (cert_annealed.c) beside it.

Arithmetic. Integers and Fractions only. exp, log and 2^x come from the enclosures below (rational
Taylor series with an explicit remainder, every step rounded outward at 320 bits). They share no code
with offset/budget/budget.py. Every call of budget.exp_enc made by the imported proof scripts is
checked against them. Floats appear only where a hex float is read as the exact rational it denotes.
"""
import contextlib
import io
import json
import re
import sys
from fractions import Fraction as F
from math import ceil, comb, floor, isqrt
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OFF = HERE.parent.parent
ARCH = Path("/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-l3-column-marginal/research/akita-completeness")
FAILS = []
BITS = 320


def check(ok, msg):
    print(("PASS " if ok else "FAIL ") + msg)
    if not ok:
        FAILS.append(msg)


def rdn(v, bits=BITS):
    v = F(v)
    if v == 0:
        return v
    sh = bits - (abs(v.numerator).bit_length() - v.denominator.bit_length())
    if sh >= 0:
        return F((v.numerator << sh) // v.denominator, 1 << sh)
    return F((v.numerator // (v.denominator << -sh)) << -sh)


def rup(v, bits=BITS):
    return -rdn(-F(v), bits)


def exp_iv(x):
    """[lo, hi] containing e^x for a rational x."""
    x = F(x)
    if x < 0:
        lo, hi = exp_iv(-x)
        return rdn(1 / hi), rup(1 / lo)
    s, y = 0, x
    while y > F(1, 4):
        y /= 2
        s += 1
    lo = hi = tlo = thi = F(1)
    n_terms = 70
    for n in range(1, n_terms):
        tlo, thi = rdn(tlo * y / n), rup(thi * y / n)
        lo += tlo
        hi += thi
    # sum_{n >= N} y^n/n! <= (y^N/N!) / (1 - y/(N+1)) <= 2 y^N/N! for y <= 1/4
    hi += 2 * rup(thi * y / n_terms)
    lo, hi = rdn(lo), rup(hi)
    for _ in range(s):
        lo, hi = rdn(lo * lo), rup(hi * hi)
    return lo, hi


def atanh_iv(t):
    """[lo, hi] containing atanh(t) for a rational 0 <= t <= 1/3."""
    assert 0 <= t <= F(1, 3)
    n_terms = 110

    def series(t, upper):
        rnd = rup if upper else rdn
        t2, term, s = t * t, t, F(0)
        for k in range(n_terms):
            s = rnd(s + term / (2 * k + 1), BITS + 16)
            term = rnd(term * t2)
        if upper:
            # sum_{k >= K} t^(2k+1)/(2k+1) <= t^(2K+1) / ((2K+1)(1 - t^2))
            s += rup(term / ((2 * n_terms + 1) * (1 - t2)))
        return s

    return series(rdn(t), False), series(rup(t), True)


LN2 = tuple(2 * v for v in atanh_iv(F(1, 3)))


def ln_iv(x):
    x = F(x)
    assert x > 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if F(2) ** e > x:
        e -= 1
    m = x / F(2) ** e
    assert 1 <= m < 2
    a_lo, a_hi = atanh_iv((m - 1) / (m + 1))
    lo = e * (LN2[0] if e >= 0 else LN2[1]) + 2 * a_lo
    hi = e * (LN2[1] if e >= 0 else LN2[0]) + 2 * a_hi
    return lo, hi


def log2_iv(x):
    a, b = ln_iv(x)
    c, d = LN2
    return min(a / c, a / d), max(b / c, b / d)


def pow2_iv(r):
    """[lo, hi] containing 2^r for a rational r."""
    r = F(r)
    a, b = sorted((r * LN2[0], r * LN2[1]))
    return exp_iv(a)[0], exp_iv(b)[1]


def dec(x, nd, upper):
    """x as a decimal string with nd places, rounded up or down."""
    s = F(x) * 10**nd
    n = ceil(s) if upper else floor(s)
    sign = "-" if n < 0 else ""
    n = abs(n)
    return f"{sign}{n // 10**nd}.{n % 10**nd:0{nd}d}"


def up12(x):
    return F(ceil(F(x) * 10**12), 10**12)


def iv_str(iv, nd=9):
    return f"[{dec(iv[0], nd, False)}, {dec(iv[1], nd, True)}]"


# ---------------------------------------------------------------- imports of the proof scripts, with checked exp

for sub in ("budget", "completeness", "hr", "completeness-v2"):
    sys.path.insert(0, str(OFF / sub))
import budget as b  # noqa: E402

EXP_CALLS = {"n": 0, "worst": F(0)}
_orig_exp_enc = b.exp_enc


def checked_exp_enc(x, bits=192):
    lo, hi = _orig_exp_enc(x, bits)
    mlo, mhi = exp_iv(x)
    assert lo <= mlo <= mhi <= hi, f"budget.exp_enc({x}) does not contain the independent enclosure"
    EXP_CALLS["n"] += 1
    EXP_CALLS["worst"] = max(EXP_CALLS["worst"], (hi - mlo) / mlo)
    return lo, hi


b.exp_enc = checked_exp_enc
import chain as ch  # noqa: E402
import finish as fin  # noqa: E402
import mkparams as mk  # noqa: E402
import v2  # noqa: E402

Q = 2**32 - 99
CITED = {
    "rho0": "0.003279282600", "rho1": "0.000000001500", "rho2": "0.008561429385", "pi3": "0.119194000000",
    "T4in": "0.089525291961", "T4ex": "0.000000000001", "T5in_E": "0.001466622266", "T5in_pi": "0.229019266418",
    "T5ex": "0.000441711531", "TTin": "0.000000000001", "TTex": "0.000000000001", "delta": "0.000000000001",
}
CITED_B = F("0.451487605665")
PRM = dict(dF=192871, dt=37656, s=254883, q=567090, d5=572607, th5=F(126110, 10**6), xT=36098785)


def part_a_self_test():
    print("## A. Enclosures (independent of budget.py)")
    e_lo, e_hi = exp_iv(1)
    print(f"e in [{dec(e_lo, 60, False)}, {dec(e_hi, 60, True)}]")
    check(F("2.718281828459045235360287471352662497757247093699959574966967") < e_lo
          and e_hi < F("2.718281828459045235360287471352662497757247093699959574966968"),
          "exp_iv(1) brackets the 60 known decimals of e")
    check(F("0.693147180559945309417232121458176568075500134360255254120680") < LN2[0]
          and LN2[1] < F("0.693147180559945309417232121458176568075500134360255254120681"),
          "the ln 2 enclosure brackets its 60 known decimals")
    a, c = ln_iv(F(10)), exp_iv(F(-128))
    check(a[1] - a[0] < F(1, 2**300) and (c[1] - c[0]) / c[0] < F(1, 2**300),
          "widths: ln(10) below 2^-300 absolute, e^-128 below 2^-300 relative")
    lo, hi = ln_iv(exp_iv(F(-128))[0])[0], ln_iv(exp_iv(F(-128))[1])[1]
    check(lo <= -128 <= hi and hi - lo < F(1, 2**290), "ln(exp(-128)) contains -128 with width below 2^-290")


def part_b_params():
    print("\n## B. hr/params.txt regenerated with every exponential checked")
    out, err = io.StringIO(), io.StringIO()
    n0 = EXP_CALLS["n"]
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        mk.main()
    check(out.getvalue() == (OFF / "hr" / "params.txt").read_text(),
          f"mkparams.main() reproduces hr/params.txt byte for byte ({EXP_CALLS['n'] - n0} exp enclosures checked)")
    text = (OFF / "hr" / "params.txt").read_text().split()
    nums = [t for t in text if re.fullmatch(r"-?0x[0-9a-f.]+p[-+]\d+", t)]
    bad = [t for t in nums if len(t.split("p")[0].replace("-", "").replace("0x", "").replace(".", "").lstrip("0")) > 14]
    check(not bad, f"all {len(nums):,} real inputs are hex floats of at most 53 bits, so strtod reads them exactly")


def read_cert():
    l3 = (HERE / "cert_l3.log").read_text()
    l5 = (HERE / "cert_l5.log").read_text()

    def lift(value, depth):
        k = int(depth)
        assert 0 < k < 2**40
        return F(float.fromhex(value)) * (1 + F(k, 2**51)), k

    m = re.search(r"^PI3 (\S+) (\d+)$", l3, re.M)
    pi3 = lift(m.group(1), m.group(2))
    ks = [(F(float.fromhex(h)),) + lift(v, k) for h, v, k in re.findall(r"^K (\S+) (\S+) (\d+)$", l5, re.M)]
    m = re.search(r"^EVEN (\S+) (\d+)$", l5, re.M)
    even = lift(m.group(1), m.group(2))
    return pi3, ks, even


def part_c_annealed():
    print("\n## C. pi_3, the even bound and K(h): cert_annealed.c (round to nearest, tracked depth) against hr/annealed.c (FE_UPWARD)")
    pi3_o, ks_o, even_o = fin.read_logs()
    (pi3, k3), ks, (even, ke) = read_cert()
    printed = pi3_o - F(1, 10**6)
    print(f"depths: pi_3 {k3:,}, even {ke:,}, K at most {max(k for _, _, k in ks):,}; "
          f"relative inflation at most {float(F(max(k3, ke, max(k for _, _, k in ks)), 2**51)):.3e}")
    print(f"pi_3: certified <= {dec(pi3, 12, True)}; hr/l3.log prints {dec(printed, 6, True)}, finish.read_logs uses {dec(pi3_o, 6, True)}")
    check(pi3 <= pi3_o, "the cited pi_3 = 0.119194 is an upper bound")
    check(pi3 <= printed + F(1, 2 * 10**6),
          "the certified pi_3 is within the half unit of the six-decimal print, so the 1e-6 added by finish.read_logs covers printf rounding")
    print(f"even: certified <= {dec(even, 15, True)}; hr/l5.log value {dec(even_o, 15, True)}")
    check(len(ks) == len(ks_o) == 53 and all(h == ho for (h, _, _), (ho, _) in zip(ks, ks_o)), "the 53 h values agree")
    over = [(h, v / vo - 1) for (h, v, _), (ho, vo) in zip(ks, ks_o) if v > vo]
    under = [(h, 1 - v / vo) for (h, v, _), (ho, vo) in zip(ks, ks_o) if v <= vo]
    print(f"K(h): certified value above the hr/l5.log value at {len(over)} of 53 points "
          f"(largest relative excess {float(max([x for _, x in over], default=0)):.3e}); below or equal at {len(under)}")
    print(f"even: certified / hr value - 1 = {float(even / even_o - 1):.3e}")
    raw_even = F(float.fromhex(re.search(r"^EVEN (\S+)", (HERE / 'cert_l5.log').read_text(), re.M).group(1)))
    raw_ks = [F(float.fromhex(v)) for v in re.findall(r"^K \S+ (\S+) \d+$", (HERE / "cert_l5.log").read_text(), re.M)]
    check(raw_even <= even_o and all(r <= vo for r, (_, vo) in zip(raw_ks, ks_o)),
          "every FE_UPWARD value of hr/l5.log is at least the round-to-nearest value (consistent with upward rounding in effect)")

    print("software upward rounding (cert_upward.c: TwoSum and fma error terms, no rounding mode):")
    up3, up5, l3o, l5o = ((HERE / "up_l3.log").read_text(), (HERE / "up_l5.log").read_text(),
                          (OFF / "hr" / "l3.log").read_text(), (OFF / "hr" / "l5.log").read_text())
    pick = lambda text: re.findall(r"^(?:K|EVEN) .*$", text, re.M)  # noqa: E731
    same = pick(up5) == pick(l5o) and len(pick(up5)) == 54
    check(same, "its 53 K(h) lines and its EVEN line equal those of hr/l5.log bit for bit, so the cited K(h) and even values are upper bounds")
    pi3_up = F(float.fromhex(re.search(r"^PI3 (\S+)$", up3, re.M).group(1)))
    print(f"pi_3 by software upward rounding <= {dec(pi3_up, 15, True)}")
    check(dec(pi3_up, 6, True) == re.search(r"PROVED pi_3 <= ([\d.]+)", l3o).group(1),
          "rounded up to six places it equals the figure printed in hr/l3.log (printf rounds up under FE_UPWARD)")
    cls = [dec(F(float.fromhex(x)), 6, True) for x in re.search(r"^CLASS (\S+) (\S+) (\S+)$", up3, re.M).groups()]
    check(cls == list(re.search(r"\(80 positions\) ([\d.]+), five \+ binary \(192\) ([\d.]+), five \(240\) ([\d.]+)", l3o).groups()),
          f"its three class sums rounded up to six places equal those of hr/l3.log: {', '.join(cls)}")
    check(pi3_up <= pi3 * (1 + F(1, 10**9)) and pi3 <= pi3_up * (1 + F(1, 10**9)), "the two certified pi_3 values agree to 1e-9 relative")
    chosen = re.search(r"^chosen h.*$", up3, re.M).group(0)
    idx = [(int(i), float.fromhex(h), int(n)) for i, h, n in re.findall(r"\[(\d+)\] (\S+) x(\d+)", chosen)]
    print("chosen h at L3: " + ", ".join(f"{h:.3f} x{n}" for _, h, n in idx)
          + "; hr/l3.log prints '" + re.search(r"^chosen h:(.*)$", l3o, re.M).group(1).strip() + "' (printf rounds each label up one grid step)")
    assert same
    return (pi3_up, ks_o, even_o), (pi3, [(h, v) for h, v, _ in ks], even)


def rho01():
    out = {}
    for name, coords, var, upper, lower in (("rho0", 5_242_880, 1024 * (31 + 4 * 10) * 64**2, 112_348, 149_797),
                                            ("rho1", 524_288, 110 * 31 * 4**2, 1_912, 2_185)):
        lo = coords * (exp_iv(-F(upper**2, 2 * var))[0] + exp_iv(-F(lower**2, 2 * var))[0])
        hi = coords * (exp_iv(-F(upper**2, 2 * var))[1] + exp_iv(-F(lower**2, 2 * var))[1])
        out[name] = (lo, hi, f"{coords:,} (exp(-{upper}^2/(2*{var:,})) + exp(-{lower}^2/(2*{var:,})))")
    return out


def pool_len(w, accept=(5999, 10000), fail_bits=(132, 100)):
    """Port of archive schedule/referee/pool.py pool_len."""
    u, v = accept
    rn, rd = fail_bits

    def chern(n):
        bu, wv = n * u, w * v
        return bu > wv and (bu - wv) ** 2 >= 224 * n * u * v

    h = 112
    least = max((w + h + isqrt((2 * w + h) * h)) * v // u, w)
    while least > w and chern(least - 1):
        least -= 1
    while not chern(least):
        least += 1
    pool = least
    for ln in range(w.bit_length(), (least - 1).bit_length() + 1):
        lo = max(w, 1 << (ln - 1))
        hi = min((1 << ln) - 1, least - 1)
        tail = (((w - 1) * ln + 161) * rd + rn - 1) // rn
        first = max(w - 1 + tail, lo)
        if first <= hi:
            pool = first
            break
    return pool


def part_d_inputs():
    print("\n## D. Cited inputs of the chain rows")
    r01 = rho01()
    for name, (lo, hi, formula) in r01.items():
        print(f"{name} = {formula} in [{dec(lo, 18, False)}, {dec(hi, 18, True)}]")
        check(hi <= F(CITED[name]), f"the cited {name} = {CITED[name]} is an upper bound")
    n0 = EXP_CALLS["n"]
    t_up, t_dn = ch.rho2(F(7, 400), F(39, 2000))
    print(f"rho2 = chain.rho2(7/400, 39/2000) <= {dec(t_up, 15, True)} + {dec(t_dn, 15, True)} = {dec(t_up + t_dn, 15, True)} "
          f"({EXP_CALLS['n'] - n0} exp enclosures checked)")
    check(t_up + t_dn <= F(CITED["rho2"]) == v2.RHO2, f"the cited rho2 = {CITED['rho2']} is an upper bound")

    bounds = json.loads((ARCH / "results" / "bounds.json").read_text())["128"]["rational"]
    alpha, beta = F(bounds["alpha"]), F(bounds["one_frequency"])
    check(alpha >= b.ALPHA == F(12, 25), f"archive certificate: alpha = {dec(alpha, 12, False)}... >= 12/25")
    check(64 * beta / b.ALPHA <= b.LOSS == F(91, 100000),
          f"annulus excess 64 beta / (12/25) = {dec(64 * beta / b.ALPHA, 12, True)} <= 0.00091 (beta = {dec(beta, 15, True)})")
    rate = F(12, 25) * F(comb(128, 31), 2**99)
    for w in (8, 7, 5):
        n = pool_len(w)
        run_out = sum(comb(n, k) * rate**k * (1 - rate) ** (n - k) for k in range(w))
        l2 = log2_iv(run_out)
        check(run_out <= b.POOL == F(1, 2**79), f"pool run-out, {w} masks, pool {n}: Pr[Bin({n}, rate) < {w}] in 2^{iv_str(l2, 6)} <= 2^-79")
    for k in (8, 7, 5):
        print(f"g_{k} = (1 - 2^-79)(1 - 0.00091)^{k} >= {dec(b.g_rows(k), 15, False)}")
    return {k: v[1] for k, v in r01.items()} | {"rho2": t_up + t_dn}


def evaluate(pi3, ks, even, rho, label):
    v2.PI3, v2.EVEN, v2.BFUN = pi3, even, fin.make_B(ks)
    v2.RHO0, v2.RHO1, v2.RHO2 = rho["rho0"], rho["rho1"], rho["rho2"]
    v2.DELTA = F(94, Q**4) + F(2**32, 2**161)
    caps, _, _ = v2.planner("L4x1_L5x1.1_Tx1.tsv")
    assert caps == {"L4": 776026197, "L5": 1603011704, "T": 1135350370}
    n0 = EXP_CALLS["n"]
    r = v2.evaluate(caps, PRM, CONSTS, {})
    print(f"{label}: {EXP_CALLS['n'] - n0} exp enclosures checked; eps(E*_4) <= {dec(r['eps4'], 12, True)}, a_4 = {dec(r['a4'], 12, False)}, "
          f"p_4 >= {dec(r['p4'], 12, False)}, rbar_4 <= {dec(r['rbar'], 12, True)}, odd <= {dec(r['odd'], 12, True)}, "
          f"x_5 = {dec(r['x5'], 12, False)}, p_5min >= {dec(r['p5'], 12, False)}")
    return r


def part_e_rows(cert_up, cert_near, rho_cert):
    print("\n## E. The twelve rows (parameters of v2.log: delta_F 192,871, delta_t 37,656, s 254,883, q 567,090, "
          "delta_5 572,607, theta_5 0.126110, x_T 36,098,785)")
    pi3_o, ks_o, even_o = fin.read_logs()
    cited_rho = {k: F(CITED[k]) for k in ("rho0", "rho1", "rho2")}
    r_o = evaluate(pi3_o, ks_o, even_o, cited_rho, "original inputs")
    assert cert_up[1] == ks_o and cert_up[2] == even_o
    r_u = dict(r_o["terms"]) | rho_cert | {"pi3": cert_up[0]}
    r_n = evaluate(*cert_near, rho_cert, "round-to-nearest inputs")
    rows = []
    print("columns: cited (completeness-final.md Section 7); reproduced (v2.evaluate on the stored logs); certified U (software-upward K, even, pi_3 "
          "and recomputed rho); certified N (round-to-nearest with tracked depth)")
    print(f"{'row':8s} {'cited':>15s} {'reproduced':>15s} {'certified U':>15s} {'certified N':>15s}  cited is an upper bound")
    for name in CITED:
        cited, orig, cu, cn = F(CITED[name]), up12(r_o["terms"][name]), up12(r_u[name]), up12(r_n["terms"][name])
        rows.append((name, cited, orig, cu, cn))
        print(f"{name:8s} {dec(cited, 12, True):>15s} {dec(orig, 12, True):>15s} {dec(cu, 12, True):>15s} {dec(cn, 12, True):>15s}  "
              f"{'yes' if cu <= cited else 'NO'}{'' if cn <= cited else ' (N is weaker by ' + dec(cn - cited, 12, True) + ')'}")
    check(all(r[1] == r[2] for r in rows), "with the stored logs every row reproduces the cited twelve digits exactly")
    check(all(r[3] <= r[1] for r in rows), "every cited row is an upper bound (certified U <= cited in all twelve rows)")
    b_cited, b_u, b_n = (sum(r[i] for r in rows) for i in (1, 3, 4))
    b_safe = sum(max(r[1], r[4]) for r in rows)
    check(b_cited == CITED_B, f"the cited rows sum to {dec(b_cited, 12, True)}")
    print(f"B certified U (sum of the certified U rows)                 <= {dec(b_u, 12, True)}")
    print(f"B certified N (sum of the certified N rows)                 <= {dec(b_n, 12, True)}")
    print(f"B with max(cited, certified N) in every row (weakest)       <= {dec(b_safe, 12, True)}")
    check(b_u <= CITED_B and b_n <= CITED_B, "both certified B are <= 0.451487605665 (completeness-final.md Section 7)")
    check(b_safe <= F("0.451487606"), "even the weakest figure is <= 0.451487606 (v2 headline)")
    check(b_safe <= F("0.451487613"), "and <= 0.451487613 (referee-v2-a's independent figure)")
    weak = [r[0] for r in rows if r[4] > r[1]]
    print("rows where the round-to-nearest certificate is weaker than the cited value: " + (", ".join(weak) if weak else "none"))
    return b_u, b_safe


def part_f_power(b_cert, b_safe):
    print("\n## F. B^256")
    out = {}
    for label, bv in (("certified B", b_cert), ("weakest B", b_safe), ("cited B", CITED_B)):
        l2 = log2_iv(bv)
        iv = (256 * l2[0], 256 * l2[1])
        out[label] = iv
        print(f"{label} = {dec(bv, 12, True)}: 256 log2 B in {iv_str(iv, 9)}")
    check(out["cited B"][0] > F("-293.694") and out["cited B"][1] <= F("-293.693"),
          "ISSUE confirmed: B <= 0.451487605665 gives B^256 <= 2^-293.693 and not 2^-293.694 (the cited figure is rounded to nearest)")
    check(out["weakest B"][1] <= F("-293.693"), "B^256 <= 2^-293.693 also for the weakest B")
    check(out["certified B"][1] <= F("-293.694"), "B^256 <= 2^-293.694 does hold for the certified B, because the certified pi_3 is below the cited 0.119194")
    for label, bv in (("certified B", b_cert), ("cited B", CITED_B)):
        check(bv**112 <= F(1, 2**128) < bv**111, f"smallest N with B^N <= 2^-128 is 112 for {label} (exact rational powers)")
    return out


def part_g_eps(b_cert, b_safe):
    print("\n## G. eps_pow, eps_samp, eps_coll and eps(0)")
    worst = None
    for g in range(1, 58):
        hi = 2 ** (g + 7) * ln_iv(1 - F(1, 2**g))[1]
        worst = hi if worst is None else max(worst, hi)
    check(worst <= -128, f"2^(g+7) ln(1 - 2^-g) <= {dec(worst, 12, True)} <= -128 for every g in 1..57, so one search fails with probability <= e^-128")
    searches = 256 * (1 + 6 * 4096 + 498)
    check(searches == 6_419_200, "searches = 256 (1 + 6*4096 + 498) = 6,419,200")
    e_lo, e_hi = exp_iv(-128)
    pow_lo, pow_hi = searches * e_lo, searches * e_hi
    print(f"e^-128 in [{dec(e_lo * 10**56, 40, False)}, {dec(e_hi * 10**56, 40, True)}] x 10^-56")
    print(f"eps_pow = 6,419,200 e^-128 in [{dec(pow_lo * 10**49, 40, False)}, {dec(pow_hi * 10**49, 40, True)}] x 10^-49")
    l_pow = (log2_iv(pow_lo)[0], log2_iv(pow_hi)[1])
    print(f"log2 eps_pow in {iv_str(l_pow, 15)}")
    check(l_pow[1] <= F("-162.051"), "eps_pow <= 2^-162.051")
    check(l_pow[0] > F("-162.0511"), "eps_pow > 2^-162.0511")

    rho8 = F(99, 2**32) ** 8
    draws = 262_528 + 256 * 356_992
    check(draws == 91_652_480, "Z_q draws = 262,528 + 256 * 356,992 = 91,652,480")
    samp = draws * rho8
    l_samp = log2_iv(samp)
    print(f"log2 eps_samp in {iv_str(l_samp, 12)}; log2 rho^8 in {iv_str(log2_iv(rho8), 12)}")
    check(l_samp[1] <= F("-176.515"), "eps_samp <= 2^-176.515")
    check(log2_iv(rho8)[1] <= F("-202.965"), "rho^8 <= 2^-202.965")
    nd = 256 * 75_246 + 5 * 6_291_712
    check(nd == 50_721_536, "N_d = 256 * 75,246 + 5 * 6,291,712 = 50,721,536")
    coll = F(nd * nd, 2**257)
    l_coll = log2_iv(coll)
    print(f"log2 eps_coll in {iv_str(l_coll, 12)}; log2 N_d in {iv_str(log2_iv(nd), 9)}")
    check(l_coll[0] > F("-205.808") and l_coll[1] <= F("-205.807"),
          "ISSUE confirmed: eps_coll = N_d^2/2^257 is <= 2^-205.807 and not <= 2^-205.808 (the cited figure is rounded to nearest)")
    check(log2_iv(nd)[1] < F("25.6"), "N_d < 2^25.6")

    eps0 = {}
    for label, bv in (("certified B", b_cert), ("weakest B", b_safe), ("cited B", CITED_B)):
        lo = pow_lo + samp + coll
        hi = bv**256 + pow_hi + samp + coll
        eps0[label] = (log2_iv(lo)[0], log2_iv(hi)[1])
        print(f"eps(0) with {label}: log2 in {iv_str(eps0[label], 15)} (lower end drops B^256, which is below 2^-293)")
    iv = eps0["weakest B"]
    check(iv[1] < F("-162.05"), "eps(0) < 2^-162.05 (headline of Theorem 8.1)")
    check(iv[1] <= F("-162.050939"), "eps(0) <= 2^-162.050939 (final.log part G)")
    ok5 = iv[1] <= F("-162.05094")
    print(("PASS " if ok5 else "NOTE ") + "eps(0) <= 2^-162.05094 " + ("holds" if ok5 else
          "does NOT hold as an upper bound: the true exponent lies in the interval above, so 2^-162.05094 is the value rounded to five places, slightly below the bound"))
    check(iv[0] > F("-162.05094") if not ok5 else True, "the exponent of eps(0) is above -162.05094 (the five-decimal figure rounds the magnitude up)")
    share = (samp + coll + b_safe**256) / pow_lo
    print(f"(eps_samp + eps_coll + B^256) / eps_pow <= {dec(share, 12, True)}; eps_pow is {dec(100 * pow_lo / (pow_hi + samp + coll + b_safe**256), 6, False)}% of eps(0)")

    unit = F(1, 2**161)
    rest_hi = b_safe**256 + pow_hi + samp + coll
    rest_lo = pow_lo + samp + coll
    check(rest_hi + (2**32 - 1) * unit < F(1, 2**129), "eps(2^32 - 1) < 2^-129")
    print(f"(eps(0)) / 2^-161 in [{dec(rest_lo / unit, 12, False)}, {dec(rest_hi / unit, 12, True)}]; "
          f"margin below 2^-129 in units of 2^-161: [{dec(1 - rest_hi / unit, 12, False)}, {dec(1 - rest_lo / unit, 12, True)}]")
    check(F("0.5173") <= 1 - rest_hi / unit and 1 - rest_lo / unit <= F("0.5174"), "the margin is 0.5173 x 2^-161 to four places")
    check(rest_lo + 2**32 * unit > F(1, 2**129), "eps(2^32) > 2^-129")
    thr = pow2_iv(F("-162.05"))[0]
    margin0 = thr - (rest_hi - coll)
    nd_max = isqrt(floor(margin0 * 2**257))
    l_nd = log2_iv(nd_max)
    print(f"largest N_d with eps(0) < 2^-162.05 is at least {nd_max:,}: log2 in {iv_str(l_nd, 6)}")
    check(l_nd[0] >= F("42.18"), "the 2^-162.05 bound holds for every N_d < 2^42.18")
    margin = F(1, 2**129) - (rest_hi - coll) - (2**32 - 1) * unit
    nd_max = isqrt(floor(margin * 2**257))
    l_nd = log2_iv(nd_max)
    print(f"largest N_d with eps(2^32 - 1) < 2^-129 is at least {nd_max:,}: log2 in {iv_str(l_nd, 6)}")
    check(l_nd[0] >= F("47.52"), "the 2^-129 bound holds for every N_d < 2^47.52")
    check(F(94, Q**4) + F(2**32, 2**161) <= F(1, 10**12), "delta = 94/q^4 + 2^32 * 2^-161 <= 1e-12")


def main():
    global CONSTS
    part_a_self_test()
    part_b_params()
    cert_up, cert_near = part_c_annealed()
    rho_cert = part_d_inputs()
    CONSTS = v2.l4_entry_constants()
    b_cert, b_safe = part_e_rows(cert_up, cert_near, rho_cert)
    part_f_power(b_cert, b_safe)
    part_g_eps(b_cert, b_safe)
    print(f"\nbudget.exp_enc calls checked against the independent enclosure: {EXP_CALLS['n']:,}; "
          f"largest relative width of a budget enclosure {float(EXP_CALLS['worst']):.3e}")
    print("all checks passed" if not FAILS else f"{len(FAILS)} FAILED")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
