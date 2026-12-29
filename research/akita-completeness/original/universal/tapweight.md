# Conditional signs in the L4 trace estimate

Use the unmodified [experiment](../Challenge.lean), arbitrary ordinary query and the two trace quantities of [rankslope](rankslope.md). Each triple lists upper log moments in the order L₀, (L₀+L₁)/2 for 7 comparisons, (L₀+L₁)/2 for 23 comparisons. Only the last two slots require the stated T₂ hypotheses. The n,e columns mean at least n active X₁ slots per column and e nonzero early T₁ multipliers per cohort as there. The e=2 unrestricted-rank line uses two late products, the other two use four. The last two columns use four or five late products as in [gaptrace](gaptrace.md), with the joint comparisons there. The numbers include the earlier exclusions in the same sense as those results. All are estimates on retained submeasures. Their exceptional probabilities, not logs, enter the final union bound separately.

| n | e | Any native rank | Four late | Five late |
|---:|---:|---:|---:|---:|
| 44 | 6 | 6.82, 8.24, 10.40 | 6.28, 6.99, 8.00 | 5.95, 6.63, 7.59 |
| 44 | 4 | 8.09, 9.67, 12.22 | 7.51, 8.29, 9.29 | 6.85, 7.57, 8.51 |
| 44 | 2 | 19.58, 23.56, 26.92 | 9.95, 10.85, 11.95 | 8.65, 9.46, 10.47 |
| 16 | 6 | 7.37, 9.19, 11.78 | 6.57, 7.40, 8.70 | 6.23, 7.03, 8.22 |
| 16 | 4 | 8.64, 10.74, 13.59 | 7.82, 8.72, 9.99 | 7.14, 7.97, 9.15 |
| 4 | 6 | 8.63, 11.58, 14.20 | 7.19, 8.47, 10.57 | 6.83, 8.03, 9.92 |
| 4 | 4 | 10.18, 13.31, 16.07 | 8.50, 9.80, 11.87 | 7.79, 8.98, 10.87 |
| 0 | 6 | 13.44, 16.35, 19.05 | 9.30, 11.67, 14.20 | 8.87, 11.01, 13.49 |
| 0 | 4 | 15.07, 18.08, 20.81 | 10.68, 13.00, 15.54 | 9.85, 11.98, 14.46 |
| 0 | 2 | 27.76, 31.38, 34.41 | 13.46, 15.90, 18.49 | 11.90, 14.18, 16.73 |

In particular the first entry applies to **every dense native array**, including arrays with repeated rows or whose span contains the prefix directions. The other columns can be used under the packet tests of [gapgrid](gapgrid.md), even without the far lift. The calculation concerns the scalar price. Neither the matrix estimate for L4 nor the missing T₂ comparisons follow from this price.

## One part

Use the same conditional high-response argument, bins and order of integration as rankslope. We change the upper estimate for each low and middle comparison integral after passing to nonnegative Fourier coefficients. With N=64 or 128 cells write M for the list of multiplicities. Each entry m gets an independent packed grid acted on by a sum of m independent masks. Keep each summed mask **fixed across the whole part**. Only at fixed masks are the auxiliary cells independent. This step uses the even powers and arithmetic mean of rankslope or the two Cauchy factors of gaptrace. It asserts no extra randomness for the physical arrays.

For one cell at these masks let Y be the sum of the grid outputs. Use f*,g* and the 32 singleton and 96 paired weights wᵢ from [cohort](cohort.md). Write B=68.754, the sum of the eight upper masses there, and put

    C=Σᵢ wᵢ g*(Yᵢ)/(224 B),   U=|E_grid C|,   V=E_grid C².

At tilt t choose p=b/N in (0,1). By Hölder in the grid, the first score costs at most Dᵣ=sharper(r,t/p)^b in valuation class r=2,4,8,16. Use the complementary parities of [sharpfull](sharpfull.md). For each of the four classes the probability is at most 2⁻ᶜ, where c is zero for the first class. For the other classes add the following integers across the independent entries of M, using [valuation](valuation.md).

| m | r=4 | r=8 | r=16 |
|---:|---:|---:|---:|
| 2 | 29 | 118 | 129 |
| 4 | 28 | 143 | 175 |
| 6 | 27 | 151 | 207 |

For the second score set u=224Bt/(1−p), x=exp(u)−1−u. Since |C|≤1, the other Hölder factor is at most (1+uU+xV)^(N−b). For each integer k tested below put Wₖ=u‖U‖ₖ+x‖V‖ₖ, the norms in the masks. On a class of mass ≤2⁻ᶜ, the integrated price is bounded by

    Dᵣ Σ_{j=0}^{N−b} binom(N−b,j) min_{k≥max(1,j)} Wₖ^j 2^(−c+⌈cj/k⌉).

Indeed expand first, then apply Hölder with exponents k/j and k/(k−j) to each positive power multiplied by the class indicator. At j=0 just use its mass. At j=k use the full moment. This avoids any independence assumption between the valuation and the middle energy. Sum over the four classes. The choices of k may be made separately in every summand.

## Single-site upper moments

For a fixed output frequency of distance h=1,…,7 from 128ℤ, the prepacking test of rankslope at a tap receiving signed sum v costs at most

    G^{w min(48,h²v²)},    G=.993612.

Here w marks a singleton or a paired site in the transposed packing. For h≥8 use .64 if |v|=1 and one otherwise. Write h=8 for this whole class. For h=2,…,7 it suffices at a single site to use h=2 since |v|≤6 and the alias bound of rankslope applies. Multiply these costs over the 128 taps, then the independent sums. Circular shifts and negations leave the single-site proofs unchanged.

At one tap write F_w(l) for the sign average of the k-th power of this cost when l of the m supports hit. Thus v is the sum of l independent fair signs. Conditional on all supports, the full average factors over taps. The next two estimates upper bound the expectation of this product over the *actual* independent colex supports.

### Exposing supports one at a time

Use this method also for any positive array A_w(l) with A_w(0)=1 in place of F_w. After i rows, the ratios for the next hit are R_w(l)=A_w(l+1)/A_w(l), 0≤l≤i. For any β≥0 put a_w=max_l (R_w(l)−βl). Within a cylinder of [the exact colex decomposition](../l3/certificate.py), let n be the free prefix length, r its number of hits and H the set of forced hits. With z=min(n,32), an upper bound on the mean ratio on this prefix is

    (31iβ + z max(a₁,a₂) + (n−z)a₂)/n.

There are only 31i previous hits in total. The prefix contains at most z singletons. Maclaurin's inequality bounds the mean product over the r-element subsets by this upper bound to power r. Multiply by (max R)^|H|, average by the exact cylinder masses, and use the bound at every step by iterated expectation. Minimizing over the tested nonnegative slopes is valid at each cylinder. No assumption is needed about the placement of the singletons relative to that prefix.

### Paying for the shell in the extended law

Use a positive rational fugacity z, replacing the colex family by *all* supports of size 31 with unchanged denominator. Before imposing the sizes, the product measure on the 128 sites has unnormalized weight (2z)^l F_w(l) per subset of the m rows at that site. The mass of the full product divided by (2¹²⁹ z³¹)^m is an upper bound. We reduce it by bounding the probability that all row sizes equal 31 in the normalized product.

Conditional on the complete supports of all other rows, a given row has independent Bernoulli entries with probabilities

    p_w(l)=2z F_w(l+1)/(F_w(l)+2z F_w(l+1)),

where l counts the other rows present. Let σ be the sum of the minima of p(1−p) over l=0,…,m−1 with multiplicities 32 and 96. The probability of size 31 is at most

    A = (1/64) Σ_{j=0}^{63} exp(σ(cos(2πj/64)−1)).

Indeed allow any size congruent to 31 modulo 64. In Fourier inversion take absolute values and use |1−p+p exp(iθ)|²=1+2p(1−p)(cos θ−1) ≤ exp(2p(1−p)(cos θ−1)). The same conditional upper bound holds if only some of the *other* sizes are given. Consequently all size restrictions together contribute a factor at most A^m. Rounded-up F values are used consistently throughout this auxiliary measure.

## Pairs of different sites

For the square of the weighted mean of a cosine, the off-diagonal term is bounded by the weighted sum over unequal sites of the two absolute mask character products for the sum and difference of their arguments, each with coefficient one half. Use the [displacement cycles](mask.md) and [residue kernel](rankslope.md). Write O_h for an upper bound on the Lᵏ norm of this term for a particular frequency of class h. Use the triangle inequality over displacements, bounding each product in Lᵏ. For the high class use the .64 test at an effective tap of absolute value one. This same-frequency calculation works for each particular cosine, including the different high frequencies separately.

For h=1 there is also the following estimate. Conditional on the m supports, let lᵢ count hits at tap i. Each directed displacement cycle is even, including the two-edge case. Split the edges alternately into two perfect matchings. Cauchy over signs bounds the expectation of the product of the k-th powers by

    (∏_{edges (i,j)} H_{w(i,j)}(lᵢ+lⱼ))^(1/2),

where H uses the F calculation for moment 2k, now through 2m hits. Indeed different edges of one matching use independent signs, and the sum or signed difference at an edge has lᵢ+lⱼ fair signs even if the supports overlap. These arguments have magnitude at most 12 so no smaller residue is needed.

Choose positive arrays A_w with A_w(0)=1 and

    A_w(x) A_w(y) ≥ H_w(x+y),    0≤x,y≤m.

The integer check in even_bound verifies every pair including zero. Bound each edge by the two factors. A second Cauchy, this time over the support law, bounds the result by the geometric mean of the expectations of the product on first endpoints and the product on second endpoints. Each has 32 singletons and 96 paired sites in some order. Both are bounded by the exposing-supports argument above.

## Combining the harmonics

Write x,y,z for the single-site Lᵏ bounds at classes 1,2,8 after multiplying across the independent entries, and d=416/224². In this paragraph use a₁,…,a₈ for the eight Fourier mass ceilings of cohort in the score's units, summing to B. The first moment norm is at most (a₁ x + (a₂+⋯+a₇)y + a₈ z)/B. For the second moment, use the triangle inequality for the norm that first takes L² in the grid and then L^(2k) over masks. In each of the first seven classes a bound for the **square** of this norm of the mean cosine is

    O_h + d(1+u_h)/2,   u_h=y for h≤3 and z otherwise.

This uses the doubled frequency in cos². For the last class, divided by its ceiling a₈, use the smaller of

    O₈+d,    O₉ + (8d/a₈²)(2+4x+24y+256z).

The first uses the triangle inequality over individual cosines. For the second take the high-frequency sum together. The diagonal uses [the Fourier square bound](sharpfull.md) and the single-site estimates. For unequal sites O₉ uses the exclusive unit test of sharpfull for *arbitrary* pairs of high frequencies. For a sum of m masks replace the three site weights by g₀, 2g₁ and Σᵢgᵢ−g₀−2g₁ with gᵢ the signed shell coefficients of rankslope. Indeed the relevant categories are magnitude zero, one or greater. The three-state transfer is the same. In both displacement calculations the ideal transfer after diagonal similarity is real symmetric. The trace-root inequality for even powers applies before any upward rounding.

Cap each square by one, take square roots, average with weights a_h/B and square again to bound ‖V‖ₖ. A bound at any larger k is also an upper bound at smaller k by monotonicity of norms on a probability space.

## Reproduction

Run [taptrace.py](taptrace.py) after the earlier comparison checks. It uses [tapweight.py](tapweight.py) and the older [two-grid calculation](groupprice.py), taking the better proved bound at a chosen tilt. For each list the three plans refer to the three estimates. Each specifies the two bins of rankslope in order. The first two entries are percentages allocating the weights to the lower planes and the high plane. The other two give b for 128 and 64 cells. In the five-late case each b is a pair for (2,2,2,e) and (2,2,e) respectively. The outer weights agree, so the Cauchy step of gaptrace applies. The integer plans are witnesses. Their numerical selection does not enter the proof.
