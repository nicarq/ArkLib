# Six middle outputs at a time

Use the original reached experiment of [mixedpair](mixedpair.md), with the [weak lift](suffix.md) at the returned root proposal. There is no restriction on the request, ordinary query or F in addition to this lift. Write N₊ and N₅ for the two translated norms in mixedpair, with the actual L2 selection. Increase the limits to

    ordinary endpoints       maxₖ N₊(k) ≤ 10,500
    exceptional endpoints    maxₖ N₅(k) ≤  9,500.

On this event the joint mass of p₃ < 1/40 plus the L3 exhaustion contribution from p₃ ≥ 1/40 is **below 2⁻¹³⁹**. One may require both inequalities without testing which endpoint occurred. Neither the excluded histories nor failure of the lift are priced by this result.

The improvement is in the distribution of the middle digit of the actual lagged response, and in the treatment of the rare endpoints. [MaskPacking.fourier_sum](../MaskPacking.lean) proves the matroid and finite-sum step. The remaining implications are written mathematics with integer arithmetic checks. Run the earlier mixedpair checks and [packrank.py](packrank.py), [packed.py](packed.py) via [replay.py](../replay.py) with `--section six_outputs`.

## A small joint probability for six digits

Fix the prospective masks. Work on one side of a paired response with m=5 or 6 independent complete digit cells and with arbitrary fixed translation. Before decomposition its vector is the translation plus a linear map from 128m independent uniform digits through [Stock.pack](../StockSource.lean) and the m signed mask multiplications. For r=0,…,15 and j=0,…,7 project onto the six outputs at

    r + 16((j+i) mod 8),    0 ≤ i < 6.

Call the integer matrix on these outputs A. Suppose for every proper subspace S of the six-dimensional binary space, at least k(6−dim S) of the columns of A modulo two lie outside S, with k positive and even. For **each prescribed six-tuple** of middle digits the probability is at most

    pₖ = (16 Cₖ / 16ᵏ)⁶,

where Cₖ counts k-tuples of numbers 0,…,15 with sum 15k/2 modulo 256.

Indeed the matrix has full binary rank by applying the condition to its span. For a subset of columns apply the hypothesis to its span or use the trivial inequality at rank six. The disjoint bases theorem gives k disjoint binary bases. Each determinant is odd and therefore invertible modulo 256. This works for signed negacyclic multiplication since reduction modulo two forgets the wrap signs.

For the absolute characteristic function f(t) of a uniform digit on ℤ/256, Fourier inversion at any output atom bounds its probability by

    256⁻⁶ Σᵤ ∏ₐ f(⟨a,u⟩)

with a running over columns of A. The translation has unit modulus. Drop all factors outside the bases, use the arithmetic mean of the k-th powers of their products and change coordinates by each transposed basis. The resulting sum bound in Lean is (Σ f(t)ᵏ)⁶ before normalization. As k is even, split into k/2 variables and k/2 negated copies and apply character orthogonality. Reflecting the latter about 15/2 gives Σ f(t)ᵏ = 256 Cₖ / 16ᵏ. Each middle digit specifies exactly 16 residues of the unrounded integer modulo 256, including across the wrap of the low digit. This proves the bound. There is no independence assertion about the six outputs.

## Counting bad mask tuples

At a fixed projection, within one mask and one input residue modulo 16 let v be the binary slice on the eight taps at that stride, rotated so its first entry corresponds to output r+16j and the first input position in the residue. Write vᵢ for the first six coordinates of its cyclic rotation down by i. As the output runs through the six positions, mask indices increase by 16 and shifting an input up by 16 shifts its column down by one. The resulting eight columns are

    v₀, v₄, two copies of vᵢ+v₈₋ᵢ for each i=1,2,3.

The two columns of each sum-difference pair coincide modulo two. Distinct input residues read disjoint mask slices, partitioning all 128 taps. Rotation and permutation preserve total Hamming weight.

For a proper S let t(v,S) count columns in this list outside S with multiplicity. Form

    Pₛ(x,y) = Σᵥ x^t(v,S) y^|v|,     Gₛ(x) = [y³¹] Pₛ(x,y)¹⁶.

This counts the entire support shell of a single mask with a weight x for each column outside S. Every one of the 2⁹⁸ actual colex supports occurs, so it is an upper bound on the weighted count on the true support list. All choices of signs in a support have the same binary projection. For a positive x<1 and c=codim S, failure for this subspace has probability at most

    x^(1−kc) (Gₛ(x)/2⁹⁸)^m.

The 16th power counts before coefficient extraction. The m-th power uses independent prospective masks. No independence of taps within a mask is needed.

The script enumerates all 2,824 proper subspaces by binary echelon forms with distinct highest pivots and no entries on any other pivot. The free entries are the non-pivot positions below each pivot. It groups them into 958 classes by codimension and histogram of (|v|,t). For x=j/32 with even j from 6 through 30, `group` returns 2⁶⁴⁰ Gₛ(x). In `fixed`, if a is the degree-eight polynomial scaled by 32⁸ and b=a¹⁶, differentiate to get ab′=16a′b, hence the coefficient recurrence checked up to order 31. The unweighted check is binom(128,31). Multiply each probability by the class size and 2²²⁰ and use its integer floor plus one, optimizing x per class. Sum and multiply by 128 for the projections. The [table](packlaw.py) with k>0 has failure <2⁻ᵇ for all these projections together for the indicated m. In particular b=40 gives 60 bases for m=5 and 80 for m=6. The value k=0 uses probability bound one with no exceptional event.

## Using the upper atoms without losing the variance

Write X for the middle energy on one side. Its mean is ≤μ and variance ≤V by [maskgrade](maskgrade.md). Within a projection all six physical weights w equal 1 or all equal 2. Put Y=(224/6)Σ d² for the six middle digits. Then X is the weighted mean of the 128 values Y with weights w/224. Indeed each position occurs six times. Thus for every nonnegative convex g, Jensen and the joint atom bound give

    E g(X) ≤ Σᵤ mᵤ g(u),    mᵤ=pₖ · #{d ∈ {−8,…,7}⁶ : (224/6) Σ d² = u}.

This upper measure may have large total mass. Use it only in the upper tail. In [packlaw.upper](packlaw.py) match moments of orders 0,1,2 to 1, μ, μ²+V. Fill the highest atoms downwards with mᵤ until the following termination. For remaining moments r,s,q at position t, put

    p=(rq−s²)/(rt²−2st+q).

If p≤mₜ, fill t with p and put the remaining r−p at a=(s−tp)/(r−p). These give a probability law W. The script verifies the moments, positive remaining variance at each step and 0≤a≤μ<t. If no rank test was used this is simply a two-point law.

Write R_h(x)=(x−h)₊ and f_h(x)=R_h(x)². Since W exhausts every upper atom strictly above t, Jensen already gives the comparison with W for R_t and for f_h at every h≥t. For h≤a, use E f_h(X)≤V+(μ−h)²=E f_h(W). Indeed at E X≥h use the full quadratic about h, otherwise the full quadratic about E X. Only an upper bound on the mean is needed.

For a<h<t set c=(t−h)/(t−a). Then

    f_h(x) ≤ c² f_a(x) + (1−c²) f_t(x) + 2c(1−c)(t−a) R_t(x).

This is exact at a and above t. At x≤t it follows by R_h(x)≤c R_a(x). The coefficients are nonnegative, hence W bounds E f_h(X) at every threshold. [MiddleTail.hinge_comparison](../MiddleTail.lean) checks this inference from the two moments, the support condition and the stated tail comparisons. The theorem `sum_hinge` in the same file proves the two-side product comparison for each hinge. The digit estimates giving the hypotheses remain written arguments.

The spline in [lag.knots](lag.py) is a nonnegative combination of a constant, a linear term and squared hinges. This class is closed under nonnegative translation of the argument. After taking the high norm in the [lagged estimate](scorewide.md), use independent copies of the appropriate W on the two sides of the middle step. The true sides on the digit grid involve disjoint inputs. The routine `stacked` rounds their summed energies up to integers and all resulting probabilities up at denominator 2¹⁰⁰. This is done only for the increasing nonnegative price after proving the moment comparison.

## Exceptional endpoints

Keep the endpoint definition and five-donor split of mixedpair on this branch. Improve the [opening bound](adapt.md) using its eleven-row product P and the ten rows held fixed through the variation proving its estimate. Separate two cases.

* Put the Boolean and last-face failures and the critical tests on rows 12,13,16–23 into the first case. Their union has probability ≤2⁻¹¹⁴ at each pre-endpoint history. Cap every opening outside P that has yet to be priced at 14,336. Integrate P with exponent one. The whole indicator is fixed through its projection comparison since these ten rows are held, and the endpoint itself is held. Afterwards drop the paired-projection restriction and use the full 114 bits. This gives `held` in [adapt.grade](adapt.py).
* Otherwise rows 12,13,16–23 pass their ordinary tests. Only the critical conditions on 6,14,15,29 remain. Cap the openings on these four rows. Give weight 4/5 in Hölder to their exceptional indicator, dropping the other tests in that factor, for a credit of (4/5)114 bits. Give weights .03 each to rows 12 and 13 and .0175 each to 16–23. In each such term insert P⁵. Integrate P first and retain only the ordinary test for the fixed row in that term. Now the regular bounds of adapt apply to these ten factors after discarding the paired-projection restriction. This gives `other`.

This split is used only after the five donor integrals. These exceptional tests do not observe any of their digits. The residual image allowance on this whole branch still uses the single 114-bit conditional estimate before the response integrations.

## Ledger

On the ordinary branch there are three mask sets. Use [maskgrade](maskgrade.md) and the new basis count for each. After the common overlap removal the mass of reaching a grade following b is ≤min(1,15·2⁻ᵇ), and on the exceptional branch it is ≤min(1,5·2⁻ᵇ). For each schedule choose its first passing grade. The exponents in packed.py take the smaller of the two endpoint estimates on the exceptional branch, so charge them twice. Each schedule including its own residual mass has sum <2⁻¹⁴⁵. The same density factors and [earlier exceptions](stark_checks.py) as in mixedpair suffice. In particular image tests are paid once per branch at fixed prospective masks before imposing any norm limits. No new independent copies of masks, fresh setup, protocol tests or retries are used.
