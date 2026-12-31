# Analytic bounds on rejection at fixed support

On `shifted`, summing even the exact tails of distinct rows charges 296 failures among 256 draws. The common shift in c22 certifies **48 of the 84 successes**. The quartic energy test in c21 certifies 26. On `regular`, c13 certifies 145 of 157. Exact row tails there would certify 148. No candidate certifies a success on `edge` or `blocked`.

Run `python -B c.py` with NumPy and SciPy. Each line lists certified successes in panel order and the sum of the gaps to enumeration. For c01 through c20, excess sums the additional one-sided failure counts over exact tails before clipping the union. Seven methods certify only the zero matrix. c03 and c20 also agree on all eight success counts, though their excesses differ.

## Common accounting

Remove exact duplicate rows. Treat the two tails separately. For either one, symmetry and sign flips reduce the event to \(Y=\sum a_i s_i\ge t\) with positive integer weights and independent fair signs. Round 14 or 16 up to the lattice \(L+2g\mathbb Z\), where \(L=\sum a_i\) and \(g=\gcd_i a_i\). Charge zero beyond \(L\). For each upper probability, use the half-mass cap by symmetry and round down to a multiple of \(2^{-n}\) for \(n\) active signs. The script checks each result against enumeration before adding tails. It then checks all 22 simultaneous lower bounds. It never multiplies probabilities for different rows.

## One-sided certificates

Write \(V=E Y^2\), \(Z=Y^2\), and \(D=\max a_i\). The binomial theorem gives each successive even moment after adding a sign. For bounds on \(Z\ge t^2\), halve the result.

| ID | Argument |
| --- | --- |
| c01 | Use Markov on powers of Z through eight. |
| c02 | Apply Cantelli to Z. The variance is the fourth moment less the squared second moment. |
| c03 | For each bad atom z, orthogonalize 1, Z, Z². The reciprocal of the sum of squared normalized evaluations at z bounds its mass by Bessel's inequality. A zero-norm polynomial excludes atoms where it is nonzero. Sum these bounds. |
| c04 | Majorize the step function on the squared lattice by a degree-six polynomial. SciPy proposes coefficients. Rationalize them, add the exact maximum shortfall to the constant and integrate using moments. |
| c05 | Comparing Taylor coefficients gives cosh(u) ≤ exp(u²/2). The subgaussian tail at t is at most (1 + t²/(512 V))⁻²⁵⁶. |
| c06 | For b > 1, divide the expectation of b^Y + b^(-Y) by twice its value at t. |
| c07 | Tilt by b^Y. Each atom has probability at most the smallest modal mass of any equal-weight binomial group under this tilt. Undo the tilt, summing the geometric series with ratio b^(-2g). |
| c08 | Under the same tilt apply Cantelli at t using the tilted mean and variance. Undo the tilt with the factor E[b^Y] b^(-t). |
| c09 | Use the nonnegative barrier 1 − cos(θY) with cos(θ) = 1 − 4/L². The characteristic function factors. Divide by twice the minimum barrier on the bad lattice. |
| c10 | Let F be the weight of negative signs. Accumulate 3^(L−F) 2^F by residue modulo seven. In each eligible class divide by the weight at the largest F ≤ (L−t)/2 in that class. Every eligible sign choice contributes at least one. Ineligible choices can alias into the sum. |
| c11 | Preserve L and move weight between two entries until one reaches zero or D. This increases their absolute difference, so averaging a convex hinge over the two signs cannot decrease its expectation. Use (Y−h)₊/(t−h) for h < t. |
| c12 | Replace each step by a jump of magnitude D with probability aᵢ²/D² and zero otherwise. For f(x) = (x−h)₊³, the symmetric average at x ± √u is convex in u. Its derivative is half the average of the convex f″ over that interval, increasing with its width. The chord between 0 and D² dominates the original step. Divide the resulting expectation by (t−h)³. |
| c13 | Round weights down to the lower endpoints of two sorted classes. Count pairs of binomial flip totals whose discounted F stays within budget. |
| c14 | Condition on j negative signs. Their positions are a uniform sample without replacement. Apply Cantelli within each layer using its exact finite population variance. |
| c15 | Draw k distinct units of weight. The coefficient of x^k in the product of (1 + (1+x)^aᵢ)/2 gives the expected number of all-positive k-subsets. Divide by the number at threshold. |
| c16 | Draw ten units with replacement. Conditional on Y the positive vote count is binomial with parameter (L+Y)/(2L). Divide its expected upper tail by its value at threshold using monotonicity. |
| c17 | Integrate one equal-weight block exactly. Bound the remaining independent sum by Cantelli for each block outcome. |
| c18 | Replace every weight by w. Either the resulting binomial sum reaches x or the error reaches t−x+1. Use symmetric Chebyshev on that error. |
| c19 | For an independent copy Y′, the events Y ≥ t and Y′ ≤ −x imply Y−Y′ ≥ t+x. Bound the difference by even moments. Lower-bound the divisor P(Y′ ≤ −x) by applying Cantelli to −Z at −(x−1)² and using symmetry. |
| c20 | Integrate the increasing deficit 1 − (1 − Z/L²)^k, normalized by its value at threshold. |

## Joint certificates

**c21** uses total energy \(T=\lVert As\rVert^2\). Failure forces T at or above the smallest squared rejecting lattice value. Expand T with the Gram matrix. Products of sign monomials cancel repeated indices. The constant term of T², its inner product with T and its squared coefficient norm give moments two through four. Twice the gcd of nonconstant coefficients gives a lattice step since each monomial changes by 0 or ±2. Apply the rational polynomial check of c04 to this single joint statistic. The fourth moment can require quartic storage in the sign count.

**c22** conditions on one equal-magnitude group of columns constant across all rows. Their shared shift is binomial. Apply c17 to each shifted residual tail and cap their sum at one *before* averaging the shift. On tied and shifted rows the remaining equal-weight groups leave zero residual variance. Tied still loses 12 successes because within-shift overlaps remain. On regular there is no useful shared shift.

## What transfers

The [Rademacher comparison abstract](https://arxiv.org/abs/math/0605340) motivated testing replacements for the signed sum. c12 uses a finite variance-matched law so that the comparison and arithmetic are self-contained. The local IACR searches supplied no needed hypothesis.

These certificates remove sign enumeration at one fixed support. They preserve the sampler. The next test is c22 on groups of stock rows with common columns, using c13 on positive residual cuts. Compare the grouped charges against exact marginal sums before averaging over supports. Common columns may disappear as groups grow. The current c13 loop takes cubic time in active signs per row. Prefix sums of binomial counts could remove one factor.

The [stock sampler](../../StockSampler.lean) uses the actual range −528 through 495 at L3. A full proof needs the induced support law of `laterMask` and a bound averaged over earlier histories for every fixed request. [Retained.third_bound](../../RetainedBudget.lean) requires `firstThree f r shortfall ≤ 2.5792 / 2^136`. The panel gives no bound on that expectation or the later fields of `Retained.Estimates` needed by `challenge_of_estimates` for [Stock.Challenge](../../Challenge.lean).
