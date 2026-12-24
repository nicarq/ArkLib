#!/usr/bin/env python3
"""Per-stage honest-prover budget for the public-offset design.

Schedule: fp32 direct, 30 variables, 73,231 bytes. Run `python3 budget.py > budget.log`.
Standard library only. The c0 inequalities and the needed-change checks are evaluated
in Fraction arithmetic (exp and cosh through rational enclosures). Lines tagged
[diag, float] only show that a bounding method does not reach a target.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, cosh, exp, floor, isqrt, log, log2, sqrt

ARC = "archive B (work/akita-l3-column-marginal/research/akita-completeness)"
SRC = {
    "q": "reconcile.md:36",
    "caps": "reconcile.md:118-120; fixed_caps.tsv (/tmp/akita-w2)",
    "intervals": "reconcile.md:114-119; ledger.md:63",
    "shapes": "reconcile.md:49-81; l4.md:21-30; l5.md:34-41,62-68",
    "order": "reconcile.md:85-86 (witness.rs:363, :1078); referee.md:46-48",
    "fixed": "referee.md:23-24 (ring_relation.rs:264 before :338); l4.md:32",
    "pack": "field_reduction.rs:362-455 (pack_tensor_base_lift_i8_digits); orbit.md:5",
    "colex": "reconcile.md:96-105 (stream.rs:10); carry/argument.md:29,39",
    "filter": "orbit.md:12-16",
    "markov": "orbit.md:20-30; l5.md:146,154 (5 and 7 rows: ledger.md:39 not rerun)",
    "encoding": "orbit.md:32-57; admissionlaw/encoding.py; encoding.log:4",
    "lemmaT": "l5.md:72-74; referee.md:128-134",
    "digitmean": "l5scope/referee/digitmean.log:1-2",
    "meas": "l5.md:86-106 (honest.log); referee.md:109-120 (100 real runs)",
    "meas4": "l4.md:129-137",
    "planner": "refs/response_model.rs:22-45,189-199",
}

Q = 2**32 - 99
HALFQ = (Q - 1) // 2
CAP = {"L4": 776026197, "L5": 1457283367, "T": 1135350370}
ALPHA = F(12, 25)
LOSS = F(91, 100000)
POOL = F(1, 2**79)
LAM = F(31, 128)
N_TRY = 4096
D = 128
W1 = 224
W2 = 416
LOG2E_LO = F(14426950408, 10**10)


def g_rows(k):
    return (1 - POOL) * (1 - LOSS) ** k


def logical_weights():
    return [1 if j % 4 == 0 else 2 for j in range(D)]


def packed_weights():
    return [1 if (j < 16 or 64 <= j < 80) else 2 for j in range(D)]


assert sum(logical_weights()) == W1 == sum(packed_weights())
assert sum(w * w for w in logical_weights()) == W2


def mant(v, bits, up):
    if v == 0:
        return F(0)
    e = v.numerator.bit_length() - v.denominator.bit_length()
    scale = F(2) ** (bits - e)
    x = v * scale
    n = -((-x.numerator) // x.denominator) if up else x.numerator // x.denominator
    return F(n) / scale


def exp_enc(x, bits=192):
    x = F(x)
    if x < 0:
        lo, hi = exp_enc(-x, bits)
        return mant(1 / hi, bits, False), mant(1 / lo, bits, True)
    s, y = 0, x
    while y > F(1, 16):
        y /= 2
        s += 1
    term, total = F(1), F(1)
    for n in range(1, 40):
        term = term * y / n
        total += term
    lo, hi = mant(total, bits, False), mant(total + 2 * term * y / 40, bits, True)
    for _ in range(s):
        lo, hi = mant(lo * lo, bits, False), mant(hi * hi, bits, True)
    return lo, hi


def cosh_hi(x):
    return (exp_enc(x)[1] + exp_enc(-x)[1]) / 2


def exp_hi(x):
    return exp_enc(x)[1]


def sqrt_hi(v):
    v = F(v)
    s = F(isqrt(v.numerator * 10**24 // v.denominator) + 1, 10**12)
    assert s * s >= v
    return s


def uniform_digit(b):
    vals = range(-b // 2, b // 2)
    e2 = F(sum(v * v for v in vals), b)
    e4 = F(sum(v**4 for v in vals), b)
    return e2, e4 - e2 * e2


def sum_pow(lo, hi, k):
    def pre(n):
        if n < 0:
            return 0
        if k == 0:
            return n + 1
        if k == 2:
            return n * (n + 1) * (2 * n + 1) // 6
        return n * (n + 1) * (2 * n + 1) * (3 * n * n + 3 * n - 1) // 30

    if lo > hi:
        return 0
    if lo >= 0:
        return pre(hi) - pre(lo - 1)
    if hi <= 0:
        return pre(-lo) - pre(-hi - 1)
    return pre(-lo) + pre(hi) - (1 if k == 0 else 0)


def digit_moments(lo, hi, b, depth):
    """(count, sum f, sum f^2) over x in [lo,hi], f = sum of squared balanced digits."""
    if lo > hi:
        return 0, 0, 0
    if depth == 1:
        return hi - lo + 1, sum_pow(lo, hi, 2), sum_pow(lo, hi, 4)
    h = b // 2
    tlo, thi = (lo + h) // b, (hi + h) // b

    def block(t, l0, l1):
        n, s1, s2 = digit_moments(t, t, b, depth - 1)
        cnt, q2, q4 = l1 - l0 + 1, sum_pow(l0, l1, 2), sum_pow(l0, l1, 4)
        return cnt, q2 + cnt * s1, q4 + 2 * s1 * q2 + cnt * s2

    if tlo == thi:
        return block(tlo, lo - b * tlo, hi - b * tlo)
    a = block(tlo, lo - b * tlo, h - 1)
    c = block(thi, -h, hi - b * thi)
    n, s1, s2 = digit_moments(tlo + 1, thi - 1, b, depth - 1)
    q2, q4 = sum_pow(-h, h - 1, 2), sum_pow(-h, h - 1, 4)
    mid = (b * n, n * q2 + b * s1, n * q4 + 2 * q2 * s1 + b * s2)
    return tuple(x + y + z for x, y, z in zip(a, c, mid))


def digit_marginals(lo, hi, b, depth):
    """Exact law of each balanced digit of x uniform on [lo,hi]."""
    h, out = b // 2, []
    for k in range(depth):
        bk = b**k
        ck = h * (bk - 1) // (b - 1)
        tl, th = (lo + ck) // bk, (hi + ck) // bk
        law = Counter()

        def cnt(t):
            return min(hi, (t + 1) * bk - ck - 1) - max(lo, t * bk - ck) + 1

        def dig(t):
            return t if k == depth - 1 else ((t + h) % b) - h

        for t in {tl, th}:
            law[dig(t)] += cnt(t)
        if th - tl > 1:
            if k == depth - 1:
                for t in range(tl + 1, th):
                    law[t] += bk
            else:
                n = th - tl - 1
                for r in range(b):
                    first = tl + 1 + ((r - (tl + 1)) % b)
                    m = 0 if first > th - 1 else (th - 1 - first) // b + 1
                    law[((r + h) % b) - h] += m * bk
        assert sum(law.values()) == hi - lo + 1
        out.append(law)
    return out


def field_range(b, depth):
    reach = (b // 2 - 1) * (b**depth - 1) // (b - 1)
    lo, hi = -HALFQ, HALFQ
    if hi > reach:
        hi, lo = reach, reach - Q + 1
    return lo, hi


@cache
def field_stats(b, depth):
    lo, hi = field_range(b, depth)
    n, s1, s2 = digit_moments(lo, hi, b, depth)
    mean = F(s1, n)
    return mean, F(s2, n) - mean * mean, digit_marginals(lo, hi, b, depth)


def colex(n_total=2**98, k=31, size=D):
    cyl, fixed, rem, top = [], [], n_total, size
    for kk in range(k, 0, -1):
        a = max((x for x in range(kk, top) if comb(x, kk) <= rem), default=None)
        if a is None:
            fixed.append(None)
            continue
        cyl.append((tuple(fixed), a, kk, F(comb(a, kk), n_total)))
        rem -= comb(a, kk)
        fixed.append(a)
        top = a
        if rem == 0:
            break
    assert rem == 0 and sum(c[3] for c in cyl) == 1
    pi = [F(0)] * size
    for fx, a, kk, w in cyl:
        for f in fx:
            pi[f] += w
        for t in range(a):
            pi[t] += w * F(kk, a)
    assert sum(pi) == k
    return [(tuple(f for f in fx if f is not None), a, kk, w) for fx, a, kk, w in cyl], pi


CYL, PI = colex()
WL = logical_weights()
WSTAR = max(sum(WL[j] * PI[(j - i) % D] for j in range(D)) for i in range(D))


def encoding_bound(shift_avg, unit=16):
    """orbit.md encoding charge with logical digits in [-unit,unit]; thresholds averaged over u in [-32,31]."""
    shell = comb(128, 31) * 2**31
    one = Counter()
    for i in range(32):
        for j in range(32 - i):
            k = 31 - i - j
            ch = comb(48, i) * comb(32, j) * comb(48, k) * 2**k
            for a in range(i + 1):
                for bb in range(j + 1):
                    one[2 * (2 * a - i) + 2 * bb - j] += ch * comb(i, a) * comb(j, bb)
    assert sum(one.values()) == shell
    seven = Counter({0: 1})
    for _ in range(7):
        nxt = Counter()
        for x, m in seven.items():
            for y, n in one.items():
                nxt[x + y] += m * n
        seven = nxt

    def hinge(d):
        a = abs(d)
        extra = F(4) if a == 0 else (F(224) * LAM / (8 * a) if a < 62 else 0)
        return max(d, 0) + extra

    def tail(upper, pivot):
        whole = sum(n * (unit * z - pivot) for z, n in seven.items() if unit * z > pivot)
        near = sum(n * (hinge(unit * z - pivot) - max(unit * z - pivot, 0)) for z, n in seven.items() if abs(unit * z - pivot) < 62)
        return (whole + near) / (shell**7 * (upper - pivot))

    shifts = range(-32, 32) if shift_avg else [0]
    factor = 128 / ALPHA**7
    hcap = factor * sum(tail(2016 - u, 1968 - u) + tail(2081 + u, 2032 + u) for u in shifts) / len(shifts)
    r = F(10238, 10000)

    def C(k):
        return (r**k + r ** (-k)) / 2

    m = (C(2 * unit) - 1) / ((2 * unit) ** 2 * 7 * 128)
    rsum = sum(r ** (-(2016 - u)) + r ** (-(2081 + u)) for u in shifts) / len(shifts)
    c = factor * rsum * (1 + 224 * LAM * (C(62) - 1) / 62**2)
    cut = 7 * 224 * unit**2 * 90 // 100
    while c * (1 + m * cut) ** 217 > hcap:
        cut = cut * 95 // 100
    return c, hcap, cut


def make_eps(c, hcap, cut):
    def eps(e):
        return min(256 * hcap, 256 * c + F(e, cut) * (hcap - c))

    return eps


def cant(v, t):
    return F(1) if t <= 0 else v / (v + t * t)


def resp_var(polys, b, cap):
    _, v2 = uniform_digit(b)
    a = sqrt_hi(polys * W2) * (sqrt_hi(v2) + 1)
    bterm = 2 * sqrt_hi(cap) / b
    return (a + bterm) ** 2


def field_seg(rings, b, depth):
    mean, var, _ = field_stats(b, depth)
    return rings * W1 * mean, rings * W2 * var


def stage_inputs(caps, e3_star):
    e2_32, v2_32 = uniform_digit(32)
    e2_64, v2_64 = uniform_digit(64)
    s4 = {
        "U low (a)": (512 * W1 * e2_32, 512 * W2 * v2_32),
        "H top (a), Markov": (WSTAR * e3_star / 1024 + F(512 * W1, 4), None),
        "P 12 openings (b)": field_seg(12, 32, 7),
        "T3 96 images (b)": field_seg(96, 32, 7),
        "C 192 binary, cap": (F(192 * 224), F(0)),
    }
    s5 = {
        "low (a)": (256 * W1 * e2_64, None),
        "top (a), cap_L4": (F(2 * caps["L4"], 64**2) + F(256 * W1, 4), None),
        "P 8 openings (b)": field_seg(8, 64, 6),
        "T 56 images (b)": field_seg(56, 64, 6),
    }
    st = {
        "low (a)": (128 * W1 * e2_64, None),
        "top (a), cap_L5": (F(2 * caps["L5"], 64**2) + F(128 * W1, 4), None),
        "P 7 openings (b)": field_seg(7, 64, 6),
        "T 56 images (b)": field_seg(56, 64, 6),
    }
    v5 = resp_var(256, 64, caps["L4"]) + s5["P 8 openings (b)"][1] + s5["T 56 images (b)"][1]
    vt = resp_var(128, 64, caps["L5"]) + st["P 7 openings (b)"][1] + st["T 56 images (b)"][1]
    x4 = [s4[k] for k in s4 if not k.startswith("H")]
    return {
        "S4": s4, "S5": s5, "ST": st,
        "mu4X": sum(m for m, _ in x4), "V4X": sum(v for _, v in x4), "EH": s4["H top (a), Markov"][0],
        "mu5": sum(m for m, _ in s5.values()), "V5": v5,
        "muT": sum(m for m, _ in st.values()), "VT": vt,
    }


def best_y(V, mu, EH, E4):
    V, mu, EH = float(V), float(mu), float(EH)
    lo, hi = 1.0, E4 - mu
    if hi <= 1:
        return None

    def f(y):
        t = E4 - y - mu
        return (1.0 if t <= 0 else V / (V + t * t)) + EH / y

    for _ in range(200):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (lo, b) if f(a) < f(b) else (a, hi)
    return int(lo)


def c0s(caps, st, eps, E4, E5, ET, r3=0, r5=0):
    y = best_y(st["V4X"], st["mu4X"], st["EH"], E4)
    c3 = F(-1) if y is None else 1 - cant(st["V4X"], F(E4 - y) - st["mu4X"]) - st["EH"] / y - r3
    c4 = g_rows(8) * (1 - F(31 * E4, caps["L4"]) - eps(E4)) - cant(st["V5"], F(E5) - st["mu5"])
    c5 = g_rows(7) * (1 - F(31 * E5, caps["L5"])) - cant(st["VT"], F(ET) - st["muT"]) - r5
    ct = g_rows(5) * (1 - F(31 * ET, caps["T"]))
    return {"L3E": c3, "L4": c4, "L5E": c5, "T": ct}, y


def optimise(caps, st, epsf, r3=0.0, r5=0.0):
    g5, g7, g8 = (float(g_rows(k)) for k in (5, 7, 8))
    V4, m4, EH, V5, m5, VT, mT = (float(st[k]) for k in ("V4X", "mu4X", "EH", "V5", "mu5", "VT", "muT"))

    def cf(V, t):
        return 1.0 if t <= 0 else V / (V + t * t)

    def c3f(E4):
        y = best_y(V4, m4, EH, E4)
        return -1.0 if y is None else 1 - cf(V4, E4 - y - m4) - EH / y - r3

    def thresholds(c):
        ET = floor((1 - c / g5) * caps["T"] / 31)
        E5 = floor((1 - (c + r5 + cf(VT, ET - mT)) / g7) * caps["L5"] / 31)
        c5c = cf(V5, E5 - m5)
        lo, hi = 0, caps["L4"] // 31
        for _ in range(64):
            mid = (lo + hi) // 2
            ok = g8 * (1 - 31 * mid / caps["L4"] - epsf(mid)) - c5c >= c
            lo, hi = (mid, hi) if ok else (lo, mid)
        return lo, E5, ET

    lo, hi = -1.0, 0.5
    for _ in range(60):
        mid = (lo + hi) / 2
        E4, E5, ET = thresholds(mid)
        lo, hi = (mid, hi) if c3f(E4) >= mid else (lo, mid)
    return thresholds(lo)


def l3_layout(top_energy):
    """Row energies of S_3 at each of 512 positions, design means (base-16 packed)."""
    e2_16, _ = uniform_digit(16)
    fm = field_stats(16, 8)[2]
    f_e = [W1 * F(sum(v * v * n for v, n in law.items()), sum(law.values())) for law in fm]
    rows = []
    for p in range(512):
        er = []
        for r in range(6):
            d = (2 * r + p) % 3
            er.append(W1 * e2_16 if d < 2 else top_energy)
        for r in range(6, 12):
            n = 512 * r + p
            if n < 5712:
                er.append(f_e[p % 8])
            elif n < 5904:
                er.append(F(W1, 2))
            else:
                er.append(F(0))
        rows.append(tuple(sorted(er)))
    return Counter(rows)


def l3_bound_float(classes, up, down, shift):
    tot = 0.0
    us = range(-shift, shift) if shift else [0]
    for er, mult in classes.items():
        def bnd(th):
            c16 = cosh(16 * th)
            gam = (c16 - 1) / 256
            lg = 0.0
            for e in er:
                fe = 1 + gam * min(256.0, float(e))
                lg += log(sum(float(w) * fe ** len(fx) * (1 + gam * float(e) / a) ** kk for fx, a, kk, w in CYL))
            tails = sum(exp(-th * (up - u)) + exp(-th * (down + u)) for u in us) / len(us)
            return exp(lg) * tails

        lo, hi = 1e-4, 0.2
        for _ in range(120):
            a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
            lo, hi = (lo, b) if bnd(a) < bnd(b) else (a, hi)
        tot += mult * D * bnd(lo)
    return tot


def l3_gauss_float(classes, up, down, shift):
    wp = packed_weights()
    vj = [float(sum(PI[(j - i) % D] * wp[i] for i in range(D))) / W1 for j in range(D)]
    tot = 0.0
    us = range(-shift, shift) if shift else [0]
    for er, mult in classes.items():
        for j in range(D):
            v = vj[j] * float(sum(er))
            tot += mult * sum(exp(-(up - u) ** 2 / (2 * v)) + exp(-(down + u) ** 2 / (2 * v)) for u in us) / len(us)
    return tot, vj


def l3_bound_exact(classes, up, down, shift, theta):
    th = F(theta)
    c16 = cosh_hi(16 * th)
    gam = (c16 - 1) / 256
    us = range(-shift, shift) if shift else [0]
    tails = sum(exp_hi(-th * (up - u)) + exp_hi(-th * (down + u)) for u in us) / len(us)
    tot = F(0)
    for er, mult in classes.items():
        prod = F(1)
        for e in er:
            fe = 1 + gam * min(F(256), e)
            row = sum(w * mant(fe ** len(fx) * mant((1 + gam * e / a) ** kk, 192, True), 192, True) for fx, a, kk, w in CYL)
            prod = mant(prod * row, 192, True)
        tot += mult * D * prod * tails
    return tot


def l5_layout():
    """Per-position digit laws of S_5 (7 rows); response top planes set to zero (favourable)."""
    low = Counter({v: 1 for v in range(-32, 32)})
    fm = field_stats(64, 6)[2]
    out = Counter()
    for p in range(128):
        laws = ["low" if p % 2 == 0 else "zero" for _ in range(4)]
        laws += [f"f{(p + 2 * (r - 4)) % 6}" for r in range(4, 7)]
        out[tuple(sorted(laws))] += 1
    return out, low, fm


def l5_F_float(alpha_pow, up, down, shift, extra=0):
    classes, low, fm = l5_layout()

    def m1(lawname, th):
        if lawname == "zero":
            return 1.0
        law = low if lawname == "low" else fm[int(lawname[1:])]
        n = sum(law.values())
        return sum(c * cosh(th * v) for v, c in law.items()) / n

    us = range(-shift, shift) if shift else [0]
    tot = 0.0
    for laws, mult in classes.items():
        def bnd(th):
            lg = 0.0
            for name in laws:
                m = m1(name, th)
                lg += 31 * log((32 * m + 96 * m * m) / 128)
            tails = sum(exp(-th * (up + extra - u)) + exp(-th * (down + extra + u)) for u in us) / len(us)
            return exp(lg) * tails

        lo, hi = 1e-5, 0.05
        for _ in range(120):
            a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
            lo, hi = (lo, b) if bnd(a) < bnd(b) else (a, hi)
        tot += mult * D * bnd(lo)
    return tot * alpha_pow


def l5_F_exact(theta, extra=0):
    th = F(theta)
    classes, low, fm = l5_layout()
    cache_m = {}

    def m1(name):
        if name not in cache_m:
            if name == "zero":
                cache_m[name] = F(1)
            else:
                law = low if name == "low" else fm[int(name[1:])]
                n = sum(law.values())
                cache_m[name] = sum(c * cosh_hi(th * v) for v, c in law.items()) / n
        return cache_m[name]

    us = range(-32, 32)
    tails = sum(exp_hi(-th * (2016 + extra - u)) + exp_hi(-th * (2081 + extra + u)) for u in us) / len(us)
    tot = F(0)
    for laws, mult in classes.items():
        prod = F(1)
        for name in laws:
            m = m1(name)
            prod = mant(prod * mant(((32 * m + 96 * m * m) / 128) ** 31, 192, True), 192, True)
        tot += mult * D * prod * tails
    return tot / ALPHA**7


def law_mgf(law, s):
    n = sum(law.values())
    return sum(c * exp(s * v * v) for v, c in law.items()) / n


def l3_fullind_ratio(up, down, shift):
    """E[B3(S_3)] / B3(mean S_3) at the mean-optimal theta, if all digits are independent."""
    e2_16, _ = uniform_digit(16)
    uni = Counter({v: 1 for v in range(-8, 8)})
    fm = field_stats(16, 8)[2]
    bit = Counter({0: 1, -1: 1})
    num = den = 0.0
    us = range(-shift, shift)
    for p in range(512):
        laws = []
        for r in range(6):
            laws.append(uni if (2 * r + p) % 3 < 2 else None)
        for r in range(6, 12):
            n = 512 * r + p
            laws.append(fm[p % 8] if n < 5712 else (bit if n < 5904 else None))

        def parts(th):
            c16 = cosh(16 * th)
            gam = (c16 - 1) / 256
            mean_l, exp_l = 0.0, 0.0
            for law in laws:
                if law is None:
                    e = 0.0
                    phi = sum(float(w) * (1 + gam * 0) ** len(fx) for fx, a, kk, w in CYL)
                    mean_l += log(phi)
                    exp_l += log(phi)
                    continue
                e = W1 * sum(v * v * c for v, c in law.items()) / sum(law.values())
                fe = 1 + gam * min(256.0, 2 * 64)
                phi_m = sum(float(w) * fe ** len(fx) * (1 + gam * e / a) ** kk for fx, a, kk, w in CYL)
                phi_e = 0.0
                for fx, a, kk, w in CYL:
                    x0 = gam * e / a
                    sl = kk * gam / (a * (1 + x0))
                    mg = law_mgf(law, sl) ** 32 * law_mgf(law, 2 * sl) ** 96
                    phi_e += float(w) * fe ** len(fx) * (1 + x0) ** kk * exp(-sl * e) * mg
                mean_l += log(phi_m)
                exp_l += log(phi_e)
            tails = sum(exp(-th * (up - u)) + exp(-th * (down + u)) for u in us) / len(us)
            return exp(mean_l) * tails, exp(exp_l) * tails

        lo, hi = 1e-3, 0.2
        for _ in range(80):
            a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
            lo, hi = (lo, b) if parts(a)[0] < parts(b)[0] else (a, hi)
        m, e = parts(lo)
        den += D * m
        num += D * e
    return num, den


def l5_fullind_ratio(extra, theta):
    classes, low, fm = l5_layout()
    us = range(-32, 32)
    tails = sum(exp(-theta * (2016 + extra - u)) + exp(-theta * (2081 + extra + u)) for u in us) / len(us)
    num = den = 0.0
    for laws, mult in classes.items():
        lm = le = 0.0
        for name in laws:
            if name == "zero":
                continue
            law = low if name == "low" else fm[int(name[1:])]
            n = sum(law.values())
            m1 = sum(c * cosh(theta * v) for v, c in law.items()) / n
            m0 = (32 * m1 + 96 * m1 * m1) / 128
            sc = 31 / (128 * m0)
            es = sum(c * exp(sc * cosh(theta * v)) for v, c in law.items()) / n
            ep = sum(c1 * c2 * exp(sc * 2 * cosh(theta * v1) * cosh(theta * v2)) for v1, c1 in law.items() for v2, c2 in law.items()) / n**2
            lm += 31 * log(m0)
            le += 31 * log(m0) - 31 + 32 * log(es) + 48 * log(ep)
        den += mult * D * exp(lm) * tails
        num += mult * D * exp(le) * tails
    return num / float(ALPHA**7), den / float(ALPHA**7)


def fmt(x, nd=0):
    return f"{float(x):,.{nd}f}"


def lg2fail(c0, n):
    if c0 <= 0:
        return "none (c0<=0)"
    return f"<= 2^-{float(n * c0 * LOG2E_LO):,.1f}"


def main():
    print("# Public-offset budget, fp32 direct 30-variable schedule")
    print(f"# inputs from {ARC}; labels: exact / archive / measured / assumed / diag")
    for k, v in SRC.items():
        print(f"src {k}: {v}")

    print("\n## 1. Digit statistics (exact)")
    for b in (16, 32, 64):
        e2, v2 = uniform_digit(b)
        assert e2 == F(b * b + 2, 12)
        print(f"uniform balanced base {b}: E d^2 = {e2} = (b^2+2)/12, Var d^2 = {v2} = {fmt(v2, 4)}")
    for b, dep in ((16, 8), (32, 7), (64, 6)):
        m, v, laws = field_stats(b, dep)
        lo, hi = field_range(b, dep)
        print(f"Z_q element, base {b} x {dep} digits, representative [{lo},{hi}]: E f = {fmt(m, 9)}, Var f = {fmt(v, 3)}, top digit law {dict(sorted(laws[-1].items()))}")
    assert abs(float(field_stats(64, 6)[0]) - 1709.000029588) < 1e-8
    assert abs(float(field_stats(32, 7)[0]) - 514.500009674) < 1e-8
    print(f"check: base 64 and base 32 means equal {SRC['digitmean']} (1709.000029588, 514.500009674)")
    print(f"packing: 32 weight-1 and 96 weight-2 logical coefficients per polynomial, sum w = {W1}, sum w^2 = {W2} [{SRC['pack']}]")

    print("\n## 2. Colex law of the unfiltered L3 masks (exact)")
    print(f"cylinders: {len(CYL)}; weight of the first (31 of [0,126)) = {fmt(CYL[0][3], 6)}")
    print(f"inclusion pi_k: k<123 between {fmt(min(PI[:123]), 6)} and {fmt(max(PI[:123]), 6)}; pi_126 = {fmt(PI[126], 6)}; pi_127 = {PI[127]}")
    print(f"W* = max_i sum_j w_j pi_(j-i) = {fmt(WSTAR, 6)} (uniform law would give 54.25)")

    print("\n## 3. L4 encoding charge with the offset (exact port of encoding.py)")
    c0e, h0e, cut0 = encoding_bound(False)
    eps0 = make_eps(c0e, h0e, cut0)
    print(f"no offset: eps(25,033,103) = {ceil(10**9 * eps0(25033103))} ppb (archive {SRC['encoding']}: 148352 upper on a 2^-96 grid)")
    c1e, h1e, cut1 = encoding_bound(True)
    eps = make_eps(c1e, h1e, cut1)
    print(f"offset u uniform on [-32,31], thresholds averaged: cut {cut1}, eps(24,000,000) = {ceil(10**9 * eps(24000000))} ppb, eps(25,033,103) = {ceil(10**9 * eps(25033103))} ppb")
    c2e, h2e, cut2 = encoding_bound(True, 17)
    eps17 = make_eps(c2e, h2e, cut2)
    print(f"same with S_4 digits enlarged to [-17,17] (needed if the L3 top digit is widened): cut {cut2}, eps(25,033,103) = {ceil(10**9 * eps17(25033103))} ppb")

    e3_star = 22750000
    print(f"\nassumed: E_3 <= E*_3 = {e3_star:,} (L2 look-ahead, not analysed; measured E_3 22,717,689 to 22,738,482 at {SRC['meas4']})")

    print("\n## 4. Stage inputs: rigorous means under the design (exact), published caps")
    st = stage_inputs(CAP, e3_star)
    meas = {
        "S4": ("23,484,000 +- 55,900 real; 23.48-23.53M staged", 23484000),
        "S5": ("44,380,400 +- 137,500 real; 44.39-44.46M staged", 44380400),
        "ST": ("34,489,200 +- 135,100 real; 34.50M staged", 34489200),
    }
    planner = {s: F(CAP[k] * 39 * 10**6, 31 * 1030000 * 40) for s, k in (("S4", "L4"), ("S5", "L5"), ("ST", "T"))}
    for s in ("S4", "S5", "ST"):
        tot = sum(m for m, _ in st[s].values())
        print(f"{s}:")
        for name, (m, v) in st[s].items():
            vs = "-" if v is None else fmt(sqrt(float(v)))
            print(f"   {name:24s} mean <= {fmt(m):>12s}   sd {vs}")
        mm = meas[s][1]
        print(f"   total mu = {fmt(tot)}; measured {meas[s][0]} [{SRC['meas']}]; gap {100 * (float(tot) / mm - 1):+.2f}%; planner model mean ~ {fmt(planner[s])} [{SRC['planner']}]")
    print(f"sd of E_5 | z  <= {fmt(sqrt(float(st['V5'])))}; sd of E_T | z <= {fmt(sqrt(float(st['VT'])))}; sd of S4 fresh part <= {fmt(sqrt(float(st['V4X'])))}")
    for s, k in (("S4", "L4"), ("S5", "L5"), ("ST", "T")):
        tot = sum(m for m, _ in st[s].values())
        print(f"room cap/31 - mu at {k}: {fmt(F(CAP[k], 31) - tot)} = {100 * float((F(CAP[k], 31) - tot) / F(CAP[k], 31)):.2f}% of cap/31")

    print("\n## 5. c0 per stage (exact at the chosen integer thresholds)")
    print("c0_L3E: L3 energy look-ahead only (Cantelli on fresh part, Markov on H); c0_L4 includes the offset encoding charge;")
    print("c0_L5E: L5 energy only (range charge of section 7 not included); c0_T: Lemma T, energy only.")
    print(f"g8 = {fmt(g_rows(8), 6)}, g7 = {fmt(g_rows(7), 6)}, g5 = {fmt(g_rows(5), 6)} [{SRC['filter']}]")
    scenarios = [
        ("published", 1, 1, 1),
        ("all x1.05", F(21, 20), F(21, 20), F(21, 20)),
        ("all x1.10", F(11, 10), F(11, 10), F(11, 10)),
        ("all x1.25", F(5, 4), F(5, 4), F(5, 4)),
        ("L5 x1.5 only", 1, F(3, 2), 1),
        ("L5 x2 only", 1, 2, 1),
    ]
    results = {}
    for name, s4, s5, sT in scenarios:
        caps = {"L4": floor(CAP["L4"] * s4), "L5": floor(CAP["L5"] * s5), "T": floor(CAP["T"] * sT)}
        sti = stage_inputs(caps, e3_star)
        ch, hh = float(c1e), float(h1e)
        th = optimise(caps, sti, lambda e: min(256 * hh, 256 * ch + e / cut1 * (hh - ch)))
        vals, y = c0s(caps, sti, eps, *th)
        results[name] = (caps, sti, th, vals)
        print(f"{name}: caps {caps}; E*_4 {th[0]:,}, E*_5 {th[1]:,}, E*_T {th[2]:,} (Markov split y = {y:,})")
        for k, v in vals.items():
            print(f"   c0_{k:4s} = {fmt(v, 5)}   (1-c0)^4096 {lg2fail(v, 4096)}   (1-c0)^65536 {lg2fail(v, 65536)}")

    print("\n## 6. L3 range (offset u in [-16,15]); union over 65,536 coefficients")
    best = l3_layout(F(0))
    print(f"S_3 position classes (L2 top-digit planes at 0, most favourable): {len(best)}; position energies {sorted(set(int(sum(k)) for k in best))}")
    print(f"assumed: L2 middle digit exactly uniform (two-level offset at L2); L2 top digit energy 0 here")
    opts = [("published, no offset", 496, 529, 0), ("published + offset", 496, 529, 16),
            ("top digit [-16,16] + offset", 528, 529, 16), ("top digit [-17,16] + offset", 528, 561, 16),
            ("top digit [-17,17] + offset", 560, 561, 16), ("top digit [-18,17] + offset", 560, 593, 16),
            ("top digit [-18,18] + offset", 592, 593, 16)]
    for name, up, down, sh in opts:
        bnd = l3_bound_float(best, up, down, sh)
        gau, _ = l3_gauss_float(best, up, down, sh)
        print(f"[diag, float] {name:30s}: chord-Chernoff union B3 = {bnd:.4f}; Gaussian-proxy sum exp(-t^2/2v) = {gau:.4f}")
    for name, up, down, sh, theta in (("top digit [-17,17] + offset", 560, 561, 16, F(45, 1000)),
                                      ("top digit [-18,18] + offset", 592, 593, 16, F(47, 1000))):
        b = l3_bound_exact(best, up, down, sh, theta)
        print(f"exact at theta={theta}: {name}: B3 <= {fmt(b, 5)}")

    print("\n## 7. L5 range (offset u in [-32,31]); filtered masks, full-shell Chernoff, alpha^-7 conditioning")
    apow = float(1 / ALPHA**7)
    fs = l5_F_float(1.0, 2016, 2081, 32)
    print(f"[diag, float] full-shell range bound at mean per-row moments: {fs:.3e}; times alpha^-7 = {apow:.2f}: {fs * apow:.4f}")
    print(f"[diag, float] same with measured kept fraction 0.792 instead of 12/25: {fs / 0.792**7:.4f}")
    for k in (2, 4, 6, 8):
        print(f"[diag, float] top digit widened by {k} each side (interval +{64 * k}): {l5_F_float(apow, 2016, 2081, 32, 64 * k):.5f}")
    for a in (F(6, 10), F(7, 10), F(3, 4), F(8, 10)):
        print(f"[diag, float] alpha = {a}: {fs / float(a) ** 7:.4f}")
    for name in ("published", "all x1.25", "L5 x2 only"):
        caps, sti, th, vals = results[name]
        print(f"{name}: c0_L5E = {fmt(vals['L5E'], 5)}; minus range charge {fs * apow:.4f} -> c0_L5 = {float(vals['L5E']) - fs * apow:.4f}")

    r3x = l3_bound_exact(best, 560, 561, 16, F(9, 200))
    r5x = l5_F_exact(F(17, 1000), 256)
    r5p = l5_F_exact(F(15, 1000), 0)
    print(f"exact at mean configuration: L5 published interval + offset, theta=15/1000: R5 <= {fmt(r5p, 4)}")
    print(f"exact at mean configuration: L5 top digit widened by 4 (interval [-2336,2271]) + offset, theta=17/1000: R5 <= {fmt(r5x, 5)}")

    print("\n## 7b. Chains with range charges included (thresholds re-balanced; exact at integer thresholds)")
    combos = [
        ("A: L3 [-17,17], L5 +256, published caps", 1, 1, 1, r3x, r5x),
        ("A: same, all caps x1.05", F(21, 20), F(21, 20), F(21, 20), r3x, r5x),
        ("A: same, all caps x1.10", F(11, 10), F(11, 10), F(11, 10), r3x, r5x),
        ("A: same, all caps x1.25", F(5, 4), F(5, 4), F(5, 4), r3x, r5x),
        ("B: L3 [-17,17], L5 published interval, L5 cap x2", 1, 2, 1, r3x, r5p),
        ("B: same, L4,T x1.10, L5 x2", F(11, 10), 2, F(11, 10), r3x, r5p),
        ("B: same, L4,T x1.25, L5 x2", F(5, 4), 2, F(5, 4), r3x, r5p),
        ("B: same, L4,T x1.25, L5 x3", F(5, 4), 3, F(5, 4), r3x, r5p),
        ("A, range charges x section 7c ratios (R3 x1.07, R5 x1.18), published caps", 1, 1, 1, r3x * F(107, 100), r5x * F(118, 100)),
        ("B, range charges x section 7c ratios (R3 x1.07, R5 x1.11), L5 cap x2", 1, 2, 1, r3x * F(107, 100), r5p * F(111, 100)),
    ]
    for name, s4, s5, sT, r3, r5 in combos:
        caps = {"L4": floor(CAP["L4"] * s4), "L5": floor(CAP["L5"] * s5), "T": floor(CAP["T"] * sT)}
        sti = stage_inputs(caps, e3_star)
        ch, hh = float(c2e), float(h2e)
        th = optimise(caps, sti, lambda e: min(256 * hh, 256 * ch + e / cut2 * (hh - ch)), float(r3), float(r5))
        vals, y = c0s(caps, sti, eps17, *th, r3=r3, r5=r5)
        mn = min(vals.values())
        print(f"{name}: E* {th}; c0 L3 {fmt(vals['L3E'], 4)}, L4 {fmt(vals['L4'], 4)}, L5 {fmt(vals['L5E'], 4)}, T {fmt(vals['T'], 4)}; min {fmt(mn, 4)} -> (1-c0)^4096 {lg2fail(mn, 4096)}")

    print("\n## 7c. Full independence of offsets: expected range bound of the actual input over its mean-configuration value")
    for lab, up, down in (("L3 top digit [-17,17]", 560, 561), ("L3 top digit [-18,18]", 592, 593)):
        num, den = l3_fullind_ratio(up, down, 16)
        print(f"[diag, float] {lab}: E[B3] <= {num:.4f} vs mean configuration {den:.4f} (ratio {num / den:.3f})")
    for lab, extra, th in (("L5 published interval", 0, 0.015), ("L5 widened by 256", 256, 0.017)):
        num, den = l5_fullind_ratio(extra, th)
        print(f"[diag, float] {lab}: E[R5] <= {num:.5f} vs mean configuration {den:.5f} (ratio {num / den:.3f})")

    print("\n## 8. Look-ahead concentration for range tests under pairwise independence")
    _, v64 = uniform_digit(64)
    sd_e = sqrt(7 * W2 * float(v64))
    mu5p = float(7 * W1 * uniform_digit(64)[0])
    _, v16 = uniform_digit(16)
    sd3 = sqrt(10 * W2 * float(v16))
    for lab, npos, mu, sd, M in (("S_5 heavy position", 64, mu5p, sd_e, 2 * 32**2), ("S_3 position", 512, 48159.0, sd3, 2 * 8**2)):
        for delta in (0.01, 0.1):
            tc = sqrt(npos / delta) * sd
            L = log(npos / delta)
            tb = (2 * L * M / 3 + sqrt((2 * L * M / 3) ** 2 + 8 * L * sd * sd)) / 2
            print(f"{lab}: mean {mu:,.0f}, sd {sd:,.0f}; union over {npos} at total {delta}: Chebyshev (pairwise) t = {tc:,.0f} (+{100 * tc / mu:.0f}%), Bernstein (full independence) t = {tb:,.0f} (+{100 * tb / mu:.1f}%)")


if __name__ == "__main__":
    main()
