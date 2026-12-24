#!/usr/bin/env python3
"""Toy test of completeness-v2.md Lemma 5.3 (first admitted) and its ratio form.

Usage: python3 -I toy_first_admitted.py > toy_first_admitted.log

Probability space, as the lemma uses it. Condition on a sigma-algebra A that fixes the stage input
S_h. Given A, attempt k = 1..K draws an outcome w_k = (mask_k, u_k), independent across k and
identically distributed: mask_k from a fixed finite law, u_k uniform and independent of mask_k.
  A'(w)  = cap(mask)                 reads the mask only
  adm(w) = A'(w) and range(mask, u)  reads the offset too, so adm is a subset of A'
  k*     = first k with adm(w_k); "exists" if some attempt is admitted
The lemma claims, for f >= 0,
  (i)   E[f(w_k*) 1{exists}] = E_1[f 1_adm] (1 - (1-p)^K) / p,   p = Pr_1[adm]
  (ii)  Pr[none admitted]    = (1-p)^K
  (iii) E[f(w_k*) 1{exists}] <= (Pr_1[A'] / p) sup_mask E_1[f | mask]   (ratio form)
and Section 7.3 claims Pr_1[A']/p <= (x + 1 - g)/(x - eps), where x = Pr_1[G and cap],
Pr_1[G] >= g, eps >= Pr_1[G and range failure], decreasing in x.

Every identity is checked by exact enumeration over all K-tuples of outcomes in Fractions, and
the two inequalities are checked against the enumerated left side. The toy includes an f that is
positively correlated with admission inside A' (the adversarial direction for selection bias) and
a 'field cell' variant where f also depends on a variable fixed before the attempts.
"""
import itertools
import random
from fractions import Fraction as F


def run_case(name, masks, n_u, cap, rng_ok, good, f, K):
    """masks: list of (mask, prob). Outcome space of one attempt: (mask, u), u in range(n_u)."""
    one = [((m, u), pm * F(1, n_u)) for m, pm in masks for u in range(n_u)]
    assert sum(p for _, p in one) == 1
    aprime = lambda w: cap(w[0])
    adm = lambda w: cap(w[0]) and rng_ok(w[0], w[1])
    p = sum(pr for w, pr in one if adm(w))
    pA = sum(pr for w, pr in one if aprime(w))
    e_fadm = sum(pr * f(w) for w, pr in one if adm(w))
    # brute force over all K-tuples
    lhs = F(0)
    none = F(0)
    for tup in itertools.product(one, repeat=K):
        pr = F(1)
        for _, q in tup:
            pr *= q
        sel = next((w for w, _ in tup if adm(w)), None)
        if sel is None:
            none += pr
        else:
            lhs += pr * f(sel)
    rhs_exact = e_fadm * (1 - (1 - p) ** K) / p
    sup_cond = max(
        sum(F(1, n_u) * f((m, u)) for u in range(n_u)) for m, _ in masks if cap(m)
    )
    ratio = pA / p * sup_cond
    x = sum(pr for w, pr in one if good(w[0]) and cap(w[0]))
    g = sum(pm for m, pm in masks if good(m))
    eps = sum(pr for w, pr in one if good(w[0]) and not rng_ok(w[0], w[1]))
    rbar = (x + 1 - g) / (x - eps) if x > eps else None
    single = sum(pr * f(w) for w, pr in one)
    ok_i = lhs == rhs_exact
    ok_ii = none == (1 - p) ** K
    ok_iii = lhs <= ratio
    ok_r = rbar is None or pA / p <= rbar
    print(f"{name}: K={K} p={float(p):.4f} Pr[A']={float(pA):.4f}")
    print(f"   (i)  E[f(sel)1{{exists}}] = {float(lhs):.6f}; formula {float(rhs_exact):.6f}; equal: {ok_i}")
    print(f"   (ii) Pr[none] = {float(none):.6f}; (1-p)^K = {float((1 - p) ** K):.6f}; equal: {ok_ii}")
    print(f"   (iii) ratio bound (Pr[A']/p) sup E_1[f|mask] = {float(ratio):.6f} >= lhs: {ok_iii}")
    print(f"   Section 7.3: Pr[A']/p = {float(pA / p):.4f} <= (x+1-g)/(x-eps) = "
          f"{'n/a' if rbar is None else f'{float(rbar):.4f}'}: {ok_r}")
    print(f"   selection bias: unconditional one-attempt mean of f = {float(single):.6f}; "
          f"selected mean / one-attempt mean = {float(lhs / single) if single else float('nan'):.3f}")
    assert ok_i and ok_ii and ok_iii and ok_r
    return lhs, single


def main():
    # masks: value z in {0,1,2,3}; cap passes for z <= 2; 'good' (G) excludes mask 3' flagged bad
    masks = [((0, True), F(3, 10)), ((1, True), F(3, 10)), ((2, True), F(1, 10)), ((3, True), F(2, 10)),
             ((1, False), F(1, 10))]
    cap = lambda m: m[0] <= 2
    good = lambda m: m[1]
    n_u = 4
    # range: y = z + u must be <= 3  (so larger u is rejected more often for larger z)
    rng_ok = lambda m, u: m[0] + u <= 3
    # f1: indicator that the low digit u is small. Admission prefers small u, so selection biases f up.
    f1 = lambda w: F(1) if w[1] <= 1 else F(0)
    # f2: a nonnegative function of both
    f2 = lambda w: F((w[0][0] + 1) * (4 - w[1]), 3)
    for K in (1, 2, 3):
        run_case("f = 1{u <= 1} (biased up by selection)", masks, n_u, cap, rng_ok, good, f1, K)
        run_case("f = (z+1)(4-u)/3", masks, n_u, cap, rng_ok, good, f2, K)

    # 'field cell' variant: f also depends on a cell c fixed before the attempts and independent of
    # them. The lemma is applied given c; the document then averages over c while using a ratio that
    # does not depend on c. Check that averaged statement directly.
    print("\nfield-cell variant: c uniform on {0,1,2}, fixed before the attempts, f = 1{u + c >= 3}")
    tot_lhs = tot_bound = F(0)
    for c in range(3):
        fc = lambda w, c=c: F(1) if w[1] + c >= 3 else F(0)
        lhs, _ = run_case(f"   c={c}", masks, n_u, cap, rng_ok, good, fc, 3)
        tot_lhs += F(1, 3) * lhs
    # averaged one-attempt conditional mean given mask (u and c uniform, independent of mask)
    avg_given_mask = sum(F(1, 12) for u in range(4) for c in range(3) if u + c >= 3)
    one = [((m, u), pm * F(1, n_u)) for m, pm in masks for u in range(n_u)]
    p = sum(pr for w, pr in one if cap(w[0]) and rng_ok(w[0], w[1]))
    pA = sum(pr for w, pr in one if cap(w[0]))
    print(f"averaged over c: E[f(sel)1{{exists}}] = {float(tot_lhs):.6f} <= (Pr[A']/p) E_(u,c)[f] = {float(pA / p * avg_given_mask):.6f}: "
          f"{tot_lhs <= pA / p * avg_given_mask}")
    assert tot_lhs <= pA / p * avg_given_mask

    # A negative control: if the 'field cell' were redrawn per attempt AND read by admission, the
    # averaged bound with the one-attempt unconditional mean would be the wrong tool. Show the size of
    # the bias the ratio has to absorb (no claim of the document is tested here).
    print("\nnegative control: cell c redrawn per attempt and read by the range test (y = z + u + c <= 4)")
    one2 = [((m, u, c), pm * F(1, n_u) * F(1, 3)) for m, pm in masks for u in range(n_u) for c in range(3)]
    adm2 = lambda w: cap(w[0]) and w[0][0] + w[1] + w[2] <= 4
    f3 = lambda w: F(1) if w[2] == 0 else F(0)
    p2 = sum(pr for w, pr in one2 if adm2(w))
    sel_mean = sum(pr * f3(w) for w, pr in one2 if adm2(w)) / p2
    print(f"   one-attempt Pr[c = 0] = 1/3; selected Pr[c = 0] = {float(sel_mean):.4f} (biased; "
          f"a cell keyed after the attempt nonce would need the ratio as well)")

    random.seed(7)
    print("\nrandomised instances (exact enumeration, K = 3):")
    for trial in range(200):
        nm = random.randint(2, 4)
        w = [random.randint(1, 5) for _ in range(nm)]
        ms = [((i, random.random() < 0.8), F(w[i], sum(w))) for i in range(nm)]
        capset = {i for i in range(nm) if random.random() < 0.7} or {0}
        table = {(i, u): random.random() < 0.6 for i in range(nm) for u in range(3)}
        if not any(table[(i, u)] for i in capset for u in range(3)):
            table[(min(capset), 0)] = True
        fv = {(i, u): F(random.randint(0, 5)) for i in range(nm) for u in range(3)}
        one = [((m, u), pm * F(1, 3)) for m, pm in ms for u in range(3)]
        capf = lambda m: m[0] in capset
        adm = lambda wv: capf(wv[0]) and table[(wv[0][0], wv[1])]
        p = sum(pr for wv, pr in one if adm(wv))
        pA = sum(pr for wv, pr in one if capf(wv[0]))
        lhs = F(0)
        for tup in itertools.product(one, repeat=3):
            pr = tup[0][1] * tup[1][1] * tup[2][1]
            sel = next((wv for wv, _ in tup if adm(wv)), None)
            if sel is not None:
                lhs += pr * fv[(sel[0][0], sel[1])]
        e_fadm = sum(pr * fv[(wv[0][0], wv[1])] for wv, pr in one if adm(wv))
        sup_cond = max(sum(F(1, 3) * fv[(m[0], u)] for u in range(3)) for m, _ in ms if capf(m))
        assert lhs == e_fadm * (1 - (1 - p) ** 3) / p
        assert lhs <= pA / p * sup_cond
    print("   200 random instances: identity (i) exact and ratio bound (iii) hold in all")


if __name__ == "__main__":
    main()
