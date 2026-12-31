# What does L2 selection change?

Run `python3 -B h.py` in this directory. Each setup in the
[history experiment](design.md) has 256 equiprobable L2 proposals. Let
`I` indicate admission and let `H = max(0,1−40p₃)`. The script uses
`32H` as an integer. It reads the L3 success probability as a cost input
and never uses a continuation value. The supplied H on failed L2 attempts
is an extension used only in comparison arguments. Such attempts pay zero.

At fixed setup write `p = E I`, `q = 1−p`, and `g = E[IH]`. Average over
setups with brackets. The fresh cost is `F = [g] = 60952/524288`.
Independence of the proposals given the setup gives a selected cost
`S = [W(p) g]` where `W(p) = sum(q^j, 0 ≤ j < 4096)`. This charges
each first success once. Its total mass is `[1−q^4096] < 1`.
At p = 0, W is 4096 and g vanishes. The exact rational S rounds to
0.18866018. This measures the selected shortfall only. The script checks
against the separate [integer calculation](exact.py). Decimal values in
the output are for display. All inequality checks use rationals with
outward rounding of square and cube roots.

## Selection comparisons

The L2 pass counts in setup order are 256, 223, 256, 256, 245, 238, 250,
32. Setup 7 contributes 636 units of fresh cost out of 7619, yet its
retry weight is almost eight. Pooling admissions in h01 gives 0.13558870
and misses this dependence. Factoring `g = p E H` in h02 undercharges
setup 7 even though the global estimate is high. The product of four
block pass rates in h22 gets four setup admissions wrong. The common
signs matter even at fixed setup.

For bounds h03 through h08 and h11 write `v = 1/p` on positive p.
Use 4096 on empty setups, which have zero fresh pass mass.
Then `S ≤ [vg]`. Write `μ` for the fresh measure restricted to passes,
so `μ(1) = [p]` and `μ(H) = F`. The following tests spend different
information about this measure.

| Test | Upper bound or deduction |
| --- | --- |
| h03 | Use `F max v`. |
| h04 | Split v at t and use `H ≤ 1` above the cutoff for the excess only. Minimize `t F + μ((v−t)₊)` at a breakpoint. |
| h05 | Hölder gives `μ(v³)^(1/3) F^(2/3)` since `H^(3/2) ≤ H`. |
| h06 | Center both v and H under normalized μ. Bound the covariance by the product of standard deviations and restore the mass. |
| h07 | Apply the triangle inequality to `√(vH) = √H + (√v−1)√H` in L² of μ. |
| h08 | Cauchy gives `μ(v(1−H)) ≥ μ(1−H)² / μ(p(1−H))`. Subtract from `μ(v)`. A zero denominator means zero clean mass. |
| h09 | Charge the first two proposals exactly and bound the remaining cost by `[q²]`. |
| h10 | On positive p the chord through the minimum m and one gives `1/p ≤ 1+q/m`. This uses one mixed moment `[qg]`. |
| h11 | Forget the pairing of the p and g lists. A subset dynamic program maximizes the assigned sum of vg subject to `g ≤ p` in every slot. The original assignment is feasible. |
| h12 | Interpolate W in q at the six distinct rates. Newton divided differences integrated against g require mixed moments `[q^j g]` only through degree five. This equality needs the exact support. |
| h14 | For each five-sign prefix take the remaining absolute row sums as radii. Count prefixes that pass for every suffix. |
| h15 | Subtract the sum of four block rejection rates from one and take the positive part. |

Both h14 and h15 give an admission floor b per setup. Monotonicity
of W and `W(p)g ≤ 1` give `min(1,W(b)g)`. The smallest inexact
selection bound was h11 at 0.19163628. It still needs every individual
g and takes exponential space in the setup count. The interpolation
in h12 needs no pairing once its mixed moments are supplied. Here
enumeration supplies them, so neither result saves work on its own.

## Fresh comparisons

In h13 convolve the two signed choices of each tap and merge identical
raw L2 outputs within a setup. Each output has a unique H because the
offset is fixed. The test checks that property. Five setups produce
256 distinct outputs each. Counting still takes exponential space in
the worst case.

For h16 project the full setup by sign table onto constants, setup
effects and sign effects. Bound the inner product of the two orthogonal
residuals by their norms. For h17 expand in sign characters at fixed
setup. Each nonconstant character contains at least one bit. Summing
absolute coefficient products over all containing bits and applying
Cauchy per bit costs at most `Σ ||ΔᵢI||₂ ||ΔᵢH||₂ / 4` above the product
of means. Here Δ subtracts the value at the flipped bit. For h18 give
the passing count the highest costs at each setup.

The tightest inexact fresh bound was h19 at 0.12757874. Let a prime
denote simultaneous sign reversal. The identity

    g = E[(I+I')H]/2 + E[(I−I')(H−H')]/4

follows by invariance. Use the unmatched mass times the maximum cost
difference for the second numerator. The first term still needs a
joint estimate. For h20 and h21 let L count rejecting physical sites.
The first uses `I ≤ 1−L+L(L−1)/2`. The second subtracts
`E[HL]²/E[HL²]` from `E H` by Cauchy on L positive, with zero
subtraction for zero second moment. These repeat union techniques
at L2 with the cost as a weight.

## Transfer to the original question

[Stock.early_score](../../EarlyStock.lean) gives p at least 0.9952801939
on a reached stock L2 input, for every fixed request and coin history.
Thus the large amplification on setup 7 cannot occur there.
[Stock.third_output](../../OutputLaw.lean) already controls selection
through L2 for every positive test. A better next experiment is h19
on actual fresh histories with fixed supports and reversed L2 signs.
Count paired passes and unmatched pairs together with their cost.
For rejected partners one must specify a bounded extension, or charge
the unmatched passing side directly. The decisive missing estimate is
the paired cost across earlier setups, offsets and random supports.
Even exact sign symmetry leaves the even term unpaid.
[Retained.third_bound](../../RetainedBudget.lean) still requires
`firstThree f r shortfall ≤ 2.5792 / 2^136` for each request.
No benchmark number establishes this premise or changes later charges.

The abstract of [Rejection Sampling with Vertical Weighted Strips](https://arxiv.org/abs/2401.09696)
suggested splitting density costs by size in h04. The abstract of
[Sharper Bounds in Lattice-Based Cryptography using the Rényi Divergence](https://eprint.iacr.asia/2017/480)
prompted the higher density moment in h05. Both deductions here are
elementary. No theorem from either paper is assumed.
