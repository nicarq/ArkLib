# Original L3 range check

The cubic comparison at DeepMind a83cc06 is useful for an elementary bound. Even with exact signs its direct optimized positive-cubic Markov step is too expensive for the current energy-only price. A separate finite Fourier proof gives a sharper bound. At physical column energy at most 51,500 the tuned table gives 0.647383137 against 0.799829408 in `slices/hits.log`. The calculation below uses the original signs, colex supports, response range and retry count.

Run `python3 -B table.py`, `python3 -B certificate.py`, `python3 -B benchmark.py` and `python3 -B eaton.py` in this directory with assertions enabled. The tuned energy table is [fourier.txt](fourier.txt). The [replay driver](../replay.py) saves each program’s output separately. All bound calculations in the certificate use rational arithmetic and outward-rounded integers. The constants in `pad.txt` were chosen numerically. Their only required property is nonnegativity, checked by the script. The numerical design is unnecessary for verification. These are mathematical proofs with arithmetic checks. The associated general hinge inequality is checked in [Cubic.lean](../Cubic.lean).

## Scope and consequences

Paths to the Akita archive below are relative to `research/akita-completeness` at 6e9f3ab2d. Fix a reached pre-L3 state, taking the original one-proposal law of `columns/argument.md` and `directl3/argument.md`. For each of 512 columns there are 12 physical cells of length 128. Each cell has 32 singletons of magnitude at most 8 and 48 pairs with magnitudes a,b satisfying a+b ≤ 16 and a ≡ b mod 2. Indeed the packed pair is (x+y,y−x) up to signs or order for |x|,|y| ≤ 8, as in `reference/argument.md` §2 and `law/prefix.hpp`. This includes binary and zero cells. Each cell has squared energy at most 14,336.

Write V for the actual column energy and E for a deterministic cap V ≤ E ≤ 172,032. For each one of 128 rotations, each of the 12 independent masks selects a support uniformly among the first 2^98 weight-31 colex ranks in 128 positions. Given supports there are 372 fair independent signs for this scalar. The fixed negacyclic signs can be absorbed. No independence is needed between rotations or columns. Integer lifting is valid since 372·16 = 5952. The two excluded thresholds are 496 and −529. By symmetry use upper tails at 496 and 529.

A column price is 65,536 times the average over its rotations of the sum of the two upper-tail bounds. A union bound gives q₃ ≤ min(1, average of the 512 prices) at the fixed history. Every table row is valid over the entire interval V ≤ E. One can take the minimum over all applicable rows and the archived price. No monotonicity assumption about independently tuned rows is necessary.

| E | Tuned table | Archived slices |
|---:|---:|---:|
| 45,000 | .166291911 | .219470478 |
| 48,000 | .321595300 | .412642988 |
| 50,000 | .484677853 | .607809318 |
| 51,500 | .647383137 | .799829408 |
| 52,000 | .710783164 | .874000206 |
| 54,000 | 1.014939122 | 1.229365873 |
| 60,000 | 2.595840856 | 3.048481130 |
| 80,000 | 23.094078439 | 25.831794095 |

For V ≤ 53,750 in every column, q₃ ≤ .972115269 and fresh independent proposals imply exhaustion below .972115269^4096 < 2^−167. The four allowances 1.20, .56, .50, .49 in `directl3/marginal.md` admit zero excess at caps 54,950, 50,700, 50,150, 50,050 respectively. For a more refined estimate at V>0, weight the 16 amplitude columns of the calculation printed by `certificate.py` by the fraction of V from each magnitude, with the same E chosen for all. Those coefficients use slightly different tilts and the uniform paired bound. One can always take the minimum with the tuned energy-only price. A price above 1 is allowed for one column since it is divided by 512 in the union bound. The argument does not estimate the probability of the corresponding histories. All first-passing transfers and earlier setup dependencies still have to be handled as in the original problem.

## What RademacherComparison actually buys

In `PaperLib/Probability/Concentration/RademacherComparison.lean` the relevant declarations in `ProbabilityTheory` are

* `integral_sum_mul_rademacher_le_padded_equal_weight` at line 506 and its Fintype variant at line 549, requiring even C² tests with convex second derivative and independent Rademachers on both sides.
* `rademacherSymmetricCubic` and its evenness, regularity and convex-second-derivative theorems at lines 677–781.
* `integral_rademacher_le_gaussianReal_of_convex_secondDeriv` at line 1264, with the variance fixed to the sum of squares, C² regularity, convex second derivative and Gaussian integrability. Finite Gaussian absolute third moment suffices here.
* `convexOn_comp_sqrt_of_even_contDiff_two` at line 129, useful for the one-coordinate rounding of the cubic expectation in `joint/admission.md` after averaging over the other signs. The translated test must first be symmetrized.

Conditioning on a support and using t≥0, symmetry turns half the expected symmetric cubic into E[(S−t)₊³]. For a threshold x>t divide by (x−t)³. The equal-weight majorant is the resulting binomial sum on M signs of size √(v/M), where v is the actual conditional variance and M is at least the number of nonzero signs. The Gaussian version is at least as large by applying the Gaussian comparison again to the equal-weight signs. These statements apply before any L3 range filtering. Neither comparison applies directly to an indicator or to signs after first-pass conditioning.

A decisive check at the level of an energy-only table takes eleven rows of constant physical magnitude 6 and one zero row. A packed pair (6,6) is produced by (0,6). This is an admissible vector for the deterministic packing and energy hypotheses. No reachability claim is needed or made for this particular vector. Every rotation and every support gives v=12,276 and a sum of exactly 341 signs of magnitude 6, at V=50,688. On the price scale the true scalar-union cost is about .321219. Even the best separate positive-cubic Markov costs using that exact distribution sum to a number in [1.1763909270,1.1763909271]. No averaging of these costs over supports or improvement of the equal-weight comparison can help at this vector. The archived increasing price is at most .799829408 there. This rules out that direct replacement. It does not preclude other tests or supplementary conditioning.

For the check put u=1/(x−t). The exact cost P(u)=E[(1+(S−x)u)₊³] is convex and continuously differentiable. `benchmark.py` bisects the exact derivative across a sign change, ending at l,r with l>1/x. P(l)+(r−l)P′(l) and P(l) bracket the global minimum by the tangent inequality. All weights are integer binomial coefficients. The earlier `joint/admission.py` already uses a different cubic bound with support averaging. The stronger `slices` baseline uses the descending-magnitude recursion in `columns/signs.cpp`.

## Finite tilted Fourier bound

Fix x in {496,529}, 0<q<1 and M=1024. For integer n let [n] denote its least nonnegative residue mod M. The periodic function

    W(n) = q^[n]/(1−q^M) + Σ_{d=1}^{48} p_d 1{n ≡ −d mod M}

uses the respective row of `pad.txt` divided by 10^6. It is nonnegative and W(n)≥q^n for n≥0. Hence 1{S≥x} ≤ q^(x−S) W(S−x) with no aliasing error. At θ=2πj/M take the unnormalized positive-sign Fourier transform

    D_j = 1/(1−q exp(iθ)) + Σ_d p_d exp(−idθ).

Fourier inversion and the triangle inequality bound the tail by

    q^x/M Σ_j |D_j| · |E[q^(−S) exp(iθS)]|.

Conjugation accounts for the sign convention. Given a support, each selected magnitude a contributes

    z_a = (q^(−a)+q^a) cos(aθ)/2 + i (q^(−a)−q^a) sin(aθ)/2.

Write h_a=(q^(−a)+q^a)/2. We check |z_a|≤h_a≤1+B₀ a²/256 with B₀≥h₁₆−1 and B₀≤.26. The common rotation average applies after absolute values. The following two bounds control the transform modulus, choosing the paired bound on the certified frequencies and the general bound elsewhere.

## Packed-pair cancellation

The standard cylinder decomposition of `selection/law.py` successively takes the largest n with binom(n,k) no larger than the rank count remaining and forces index n in the leftover ranks. Each resulting cylinder has k optional draws from 0 through n−1 without replacement, 31−k forced positions and mass binom(n,k)/2^98. Different rows have independent cylinder draws.

On a frequency accepted by `check_pair`, |z_a|≤1 for a≤8. For every possible complete pair with larger magnitude a≥9 and companion b define

    β=max(3/2, |z_a+z_b|),    γ=max(1, |z_a z_b|).

The check guarantees β+γ≤3. Pairs with both magnitudes ≤8 already admit (β,γ)=(2,1). For n≥104, group complete pairs inside the optional positions. The optional numerator is the degree-k coefficient of Π_i (1+z_i u). Taking absolute values after multiplying factors within each pair gives an upper bound by nonnegative factors 1+βu+γu², and 1+cu for single sites with c=1 or 1.26 according as they are small or possibly large.

One can replace every such pair polynomial by (1+u)² without decreasing this coefficient. For the other factors let A_m be the coefficient at m=k−2. At least n−2−2m of the other physical sites are untouched in each contributing monomial. Adding a degree to an untouched factor gives at least 3/4 per untouched physical site in total weight. A resulting monomial can be counted at most m+1 times. Thus A_{m+1} ≥ (3/4)(n−2−2m) A_m/(m+1) ≥ A_m, the latter inequality checked for these cylinders. The replacement gains (2−β)A_{k−1}−(γ−1)A_{k−2}≥0.

At most 128−n optional sites have a missing partner. Ordinary Maclaurin, also obtained by equalizing pairs at fixed sum, bounds the optional average by (1+.26(128−n)/n)^k. Multiply by 1.26^(31−k) for the forced entries. For n<104 take 1.26^31. Averaging by cylinder mass and raising to the twelfth gives H≤13.311130048264839. This bound applies to the transform before using Fourier inversion.

## Sharpened power mean for the other frequencies

Set y_i=max(1,|z_i|), r=93/115. If

    r(k−1) ≥ (1−r)·1.26(n−k),

then the elementary symmetric mean satisfies

    e_k(y)/binom(n,k) ≤ (Σ_i y_i^r/n)^(k/r).

To prove it, fix two entries a≥b, both in [1,1.26]. Put A=e_{k−1} and C=e_{k−2} of the other n−2 entries. Counting extensions gives (k−1)A≤1.26(n−k)C. At constant a^r+b^r the derivative in a^r of the full e_k is

    [a^(1−r)(A+bC) − b^(1−r)(A+aC)]/r.

For a>b this is nonpositive because A/C≤r/(1−r)≤(a^r−b^r)/(b^(r−1)−a^(r−1)), the last inequality following by integrating the derivatives on [b,a] where s≥1. Equalizing a^r,b^r therefore never decreases the value. Take a maximizer minimizing the sum of squares of the powered entries on the compact constrained box to conclude that all can be equalized.

Let b_i=y_i^r−1, so 0≤b_i≤rB₀ a_i²/256. For a cylinder use inclusion weights p_i equal to k/n on optional sites, 1 on forced sites and 0 otherwise. The preceding inequality and weighted arithmetic-geometric mean including the forced sites give a row bound (1+Σ p_i b_i/31)^(31/r). Cylinders failing the displayed condition use 1.26^31 directly.

For an effective row bound set p=31/126, choose w_i=p through index 122, p−.023 at 123–125, .135 at 126, and 0 at 127. Put t=Σ w_i b_i. Divide the row bound by (1+t/31)^(31/r). For a good cylinder the ratio is bounded by

    exp(Σ_i (p_i−w_i) u_i),    u_i=b_i/[r(1+t/31)] ∈ [0,.26].

For a bad one keep 1.26^31. The same u vector is shared across all good cylinders in a row. Replace the contribution at indices 0–120 by .26 times the sum of the positive differences as an upper bound for each cylinder. Index 127 is always absent. The remaining weighted sum of exponentials is convex in the six variables 121–126, so the 64 corners suffice. `cylinder_bound` verifies a factor ≤1.00002. Taking the twelfth power of the actual outward-rounded factor gives K≤1.000219048406. Combining the 12 rows by AM–GM bounds the transform at a rotation by

    K f(T),    f(t)=(1+t/372)^460,    T=Σ_i w_i b_i

with the row weights used in the rotated coordinates. The exponent 460 equals 372/r.

## Rotation and amplitude averaging

Let A=Σ_i b_i, B≥rB₀ the rounded cap, D=2p+.069−.135. Each rotation satisfies pA−12DB≤T≤pA because the weight deficits in each row sum to D. Every entry visits every support position once. Therefore the mean of T over rotations equals pA−DA/128. The chord of f on this interval bounds its average by

    g(A) = (1−A/(1536B)) f(pA) + A/(1536B) f(pA−12DB).

This is increasing and convex on [0,768B]. Indeed for j=1,2, differentiating and bounding f^(j−1)(u)−f^(j−1)(u−12DB) by 12DB f^j(u) gives

    g^(j)(A) ≥ p^(j−1) f^(j)(pA) [(1−A/(1536B))p − j D/128] ≥ 0.

All arguments exceed −372. For actual energy V>0 write λ_a for the fraction of that energy contributed by magnitude a. Then A=Σ_a λ_a V b(a)/a² where b(a)=max(1,|z_a|)^r−1. Increase V to its cap E and use Jensen. The transform average is at most K Σ_a λ_a g(E b(a)/a²). The script verifies the range also after rounding. A zero column has no failure. The weights λ_a are common across frequencies and both tails, so one takes their weighted average or the largest coefficient only after the two Fourier sums.

## Numerical enclosure

`certificate.py` uses scale 10^24. Sines and cosines at the 1024th roots of unity are enclosed via quadrant reflection and the positive half-angle square root, using integer square roots. Rectangular complex bounds handle |D_j|, |z_a| and the pair check. `exp_up` uses exp(t)≤(1−t/2^24)^(−2^24) for t<2^24. Every positive power in the numerical inequalities is rounded upward by repeated squaring. For u≥0 the third Taylor polynomial of (1+u)^r−1 is an upper bound since its fourth derivative is negative. Monotonicity of g permits using this upper bound in the scalar argument. All final prices round each tail up to a billionth before addition. The independent optimization of the pads or tilts makes no assumption about the measured distribution of the witnesses.

## Tuned table and interpolation

The tuned `table.py` uses exactly the same proof. In the bound for complete-pair frequencies replace .26 throughout the final expression for H by h₁₆−1. The 3/2 bound, pair verification and all comparisons are unchanged. The remaining colex and exponential comparison still uses the uniform .26. Select the two rational tilts separately on each interval in `table.py`, keeping them fixed at both endpoints of that interval.

For each magnitude a, the exact formula for the bound is convex in E at fixed tilts. All terms depending on E have the form of g evaluated at a positive multiple of E. Positive weighted sums and the maximum over a preserve convexity. Thus the chord between any two certified endpoint prices for these same tilts is an upper bound throughout, including where the rounding operations in the code would jump. The script interpolates each amplitude before maximizing. It takes the minimum at shared endpoints and then a suffix minimum, since a price at a larger cap also holds at any smaller energy. For E·372 < 496² Cauchy–Schwarz gives zero directly. The emitted grid uses upward energy rounding to multiples of 50 and units of 10^−9 for the column price. It ends at price 512 for E=143,100. All higher energies may also use 512 because the union of all events in one column has probability at most 1. For a direct replacement of the old price function take the minimum of the two after extending both with 512 beyond their respective last grid points.

The input `pad.txt` is a finite list of rational coefficients. They were chosen by a floating-point search at E=51,500 with (x,q)=(496,.963) and (529,.961). The optimizer and estimates are outside the proof. The checker works for any nonnegative coefficients and certifies the chosen list directly.

## Direct positive application of the DeepMind theorem

Run `python3 -B eaton.py` with `rows.py` and the preceding checker present. At V≤46,000 the direct equal-weight comparison plus the colex reduction here gives .915200696 and hence a 4,096-attempt exhaustion bound below 2^−523 if all columns meet that cap. It improves the older .960637 in `joint/admission.md`, but the existing .760181234 in `exterior/argument.md` is better. At V≤51,500 the best of the three tested pairs of fixed hinges costs 2.645663626. This explains why the direct comparison is not the preferred price.

For a fixed support write m=v/256 for the actual variance v. By the even-cubic theorem, for each of (x,t)=(496,425),(529,462), the upper-tail cost is bounded by the binomial expectation of

    ((16√(m/372) Σ_i ε_i − t)₊/(x−t))³.

Use all 372 signs, including zero coefficients. This expression after averaging the signs is increasing and convex in m. For each positive signed sum the only nonconstant summand is (c√m−t)₊³ for c>0. On its positive piece its second derivative is 3c(c²m−t²)/(4m^(3/2)), with continuous first derivative at the join. Alternatively the even-cubic square-root theorem gives convexity directly. The script adds the two tails, rounds the square root factor upward to units of 10^−17, uses exact binomial weights, rounds at 2^100, and raises each integer ordinate as needed to preserve convexity. Linear interpolation dominates the exact cost throughout.

Before support selection put a_i²/256 at every physical input. The average over supports and rotations of the convex increasing interpolant on the sum selected is increasing and convex in these inputs. Increase the total to E/256, push pairs of fractional inputs to an endpoint at fixed sum and interpolate the last coordinate as in `slices/support.md`. For each binary total m it suffices to bound the expectation for the number of active inputs hit. The following verified comparison works for any increasing convex cost of this number.

Delete position 127 when active. For the remaining row let l count active sites ≤122, b active sites 123–125 and h the indicator of site 126. For a worst case choose positions 0 through l−1 at the front. Pair a support containing the later site alone with the one replacing it by the earlier site. Colex ranks only decrease in this replacement. Paired contributions at the old and new placements cancel, and any unmatched support favors earlier activity. Sites 123–125 are exchangeable by the cylinder list. For n=l+b+h from 1 to 126 let U_n be hits among n active entries in 31 draws out of 126 without replacement. `rows.py` forms the actual hit law by enumerating the 30 cylinders and using the hypergeometric counts on optional positions. `eaton.py` checks increasing-convex domination by a mixture of U_n and U_{n−1}, with weight .039 b+.118 h on the latter. For n=0 use zero and for n=127 take one deletion and U_126. The checks sum upper tails twice at each integer threshold to compare the positive-part linear functions. These generate all increasing convex sequences up to a constant.

Conditioning on all other rows allows successive substitutions. Given the independent deletions, balancing the remaining active counts preserves or increases any convex cost. The same twice-summed inequality is checked on all unequal pairs differing by at least two, replacing (i,j) by (i+1,j−1) when i<j. The expectations at balanced counts are checked increasing and convex for totals through 215. At most d=min(m,24) inputs are deleted and their mean over rotations and auxiliary deletions is at least (1+3·.039+.118)m/128. Use the chord between the balanced expectations at m−d and m at this mean, as in the earlier slices calculation. The mean bound is valid at n=127 because a deletion there is certain. Finally combine the two adjacent binary totals and scale by 65,536. All scalar supports are integrated before charging a union, with no assumptions on independence after selection.

The associated `KmtRadTail.lean` theorem `rad_cramer_rel_tail_bounds` at line 1011 is existential. Its displayed proof chooses the minimum variance (2400 M)² for maximal magnitude M≥1. The largest possible variance here is 372 M². The displayed constants cannot certify this case at any rescaling.
