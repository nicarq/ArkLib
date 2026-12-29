# A sufficient L4 estimate with all twelve openings charged

[The five-row estimate](../universal/allseed.md) pays for all 96 T₃ products on a weak lift with the two matrix tests below. The averaged excess is a separate sufficient condition with its own obligations.

Use the original fp32 experiment of [Challenge.lean](../Challenge.lean) and the weak lift of [suffix.md](../universal/suffix.md) or the specified deficient extension of [damaged.md](../universal/damaged.md). There is no fixed-row test on F, no zero-query requirement and no assumption that twelve openings pass an energy cutoff. All estimates are on the reached measure with the original first passing proposals. A missing hypothesis on this measure still needs a probability estimate or a separate argument.

Use the two averages of [reflected.md](reflected.md), the same 62 high products off M and the separate two-product marginal on M=[208,224) of [lastpair.md](../universal/lastpair.md). Let E be the event that the earlier comparisons and indicated tests hold and that p₃≥1/40. Require the original T₃ comparison with C₃≤0, as defined in [images.md](../images.md), and the two matrix tests below. The first line of the following table gives

    Pr[E and p₄<1/40] ≤ exp(−90.35) < 2⁻¹³⁰.

This includes the L3 opening exclusions, the mask-plane exclusions and the two-step last-pair comparison errors in reflected.md. The previous trace and rank exclusions are external, paid once on the original paths. The estimate supplies both L4 requirements of [TierBudget.lean](../TierBudget.lean) on E. It does **not** establish E or the requested theorem for unrestricted inputs.

| Upper log L for the paired trace | Additional comparisons | Negative log for p₄<1/200 | For 1/200≤p₄<1/40 |
|---:|---|---:|---:|
| 11.38 | none | 90.35 | 90.35 |
| 13.55 | B₃,V₃ after T₃ | 90.15 | 108 log 2 |
| 13.61 | full T₃,B₃,V₃ | 91.00 | 108 log 2 |

Here B₃ includes both opening reductions D₃. Only the last two rows use the binary estimate of [tierprice.md](tierprice.md), and only the last uses its variance estimate. On the weak and damaged lifts the first trace requirement follows from [halfpair.md](../universal/halfpair.md) with seven lists from [together.md](../universal/together.md) or its damaged version. That trace proof allows all fifteen exceptional native products in the latter comparison. A larger L can instead be used for the weighted excess described below. Each row is a standalone calculation.

## Changing the primary rows

The no-B₃ calculation also works with the five rows of [imagehash.md](../universal/imagehash.md) and both six-row layouts in [sixhash.md](../universal/sixhash.md). In units of 16 the sorted counts are (10,8,6,4,3), (10,7,6,4,3,1) or (9,8,6,4,3,1). Include row 11 in every row test below. With m primary rows replace 12 and 16 in the two-mark counts by m(m−1) and m². One extra row of primary count zero may be charged even when the M mask is a primary mask. Use all m entries in each grid sum. With the same s and the stated hypotheses, the negative logs for these layouts are at least 90.20 at L=11.38 and 92.36 at L=8.48. The latter trace bound uses [linearphase.md](../universal/linearphase.md) on the weak lift.

For five rows the positive integral in imagehash.md pays for 40 of the 96 T₃ products and the two image inclusions in [smallgamma.md](../universal/smallgamma.md) suffice to pay the other 56. The six-row version pays for 48 given its single-offset condition on F, and then only the first image inclusion is needed. These are sufficient conditions with additional stated exceptional costs. The input and reached-history probability of the inclusions remain open. In using these results integrate the actual O₃ first, remove the second B₂ on the retained prefix, integrate B₂ and the donor T₃ readings together, then use the image inclusions on the resulting law before splitting M. The C₃ requirement is then exhausted. The two matrix prices or the averaged excess below are still necessary.

## Asymmetric matrix tests

As in reflected.md use C for the centered matrix with 496 cells at their logical means. For C₀ one choice is to set **all** 2400 image cells to their packed means, subtracting the corresponding energy scalar per mask row. Keep the binary values from the two independent B₂ fields, actual D₂ and retained prefix as in [hashlaw.md](../universal/hashlaw.md). Put C₁=2C−C₀. The scalars a₀,a₁ are still those of [pairedtrace.md](../universal/pairedtrace.md). The definition of C₀ must only use data retained in the second, M-only comparison. The matrix tests must be independent of the prospective mask and point.

Use [rowschur.md](rowschur.md) separately on each matrix. For a chosen conjugate plane P and λ put R=Cᵢ−λPPᵀ. One may use V=R plus the blockwise negative parts of its diagonal blocks, or any V≥R with positive semidefinite diagonal blocks as in [rowtier.md](rowtier.md). Preserve the signed shift by four. The following numbers are upper bounds. Here f is the **absolute** operator norm. The columns h,v,q,α are for each of rows 6,7,8,9,10, in that order of statistics, with Qⱼ projecting on mask row j.

| Matrix | λ | tr V | tr V² | f | λmax(PᵀVP) | ‖VP‖ | tr QⱼV | ‖QⱼVQⱼ‖ | tr QⱼV² | ‖QⱼP‖² |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| C₀ | 23.5 | 60 | 140 | 4 | .07 | .11 | 7 | .7 | 15 | .15 |
| C₁ | 25 | 140 | 1100 | 4 | .20 | .35 | 24 | 1.4 | 170 | .18 |

For a unit plane direction z require Σ zⱼ⁴≤.0013 and max zⱼ²≤.003. Require sums of projector diagonals ≥.015 at each of the two positions 126,127 modulo 128 and combined sum ≤.032. These bounds suffice in [fewangle.md](fewangle.md) for the projection cut at 51 with error exp(−108) per prospective plane. In the lower bound on the scalar derivative use cosh x−1≤2x²/3 through x²=.003·1140 as checked by the Taylor series in verify(). The common-grade translation cost in rowschur.md uses the new combined sum .032. Both checks are performed before any use of the clip.

## Order of integration

Apply the implications of p₃≥1/40 and the T₃ hypothesis at the original source, including the later comparisons for a chosen row of the first table. Apply the cut on both planes before extending the 62 high products, exactly as in reflected.md. The clipping charge is ≤80 exp(−108) once. On the actual source use [open12.md](open12.md) on **all** twelve openings U at the actual L3 point. It includes the cases where one Boolean axis survives and uses no independent binary suffix. Pay its absolute exceptions once as bounded events. With s=.9·step·10⁻⁶, integrate exp(s(U−12·115248)) at fixed earlier state and prospective masks. The remaining integrand is independent of the point because the implications of any point-dependent gates and comparisons have already been used. For the first region take the stated log bound at each step. For the second use step 60 throughout and the factor exp(−30.91). Its masks may be partitioned afresh. Neither indicator of the opening tests is kept in the subsequent comparison.

Now apply the two positive comparisons in hashlaw.md as in reflected.md. The opening factor in each integrand of that Fourier proof is simply one. This removes the need to reserve faces or use the 4/3 exponent for the response on those faces. The 496 positions enter at the ordinary exponent throughout. Use the same Gaussian clip, signed rounding, estimate at M, paired trace centering and Cauchy inequality as in reflected.md. For the factor 1000/999 the code charges the entire factor instead of its .9 power. The independent density allowances are unchanged. For the last line the T₃ discard of 2⁻¹³⁸ is included before tilting.

## Mask prices

Keep the distance classes of reflected.md on the four primary masks and the M donor. The additional row 9 can only appear in a distance test. On the four primary masks use the grid test of [mixedcost.md](mixedcost.md) at the single ordinary step with rate 39. There are 11,9,7,4 units of sixteen columns. For the first opening region use the following costs. For classes 7 and 6 use the second grid tests on the other primary masks at rate 32 and the listed one-mark step. If another test fails, use the two-mark step, dropping all low-grid tests after retaining the two separate mask restrictions.

| Class | 8 | 7 | 7 two marks | 6 | 6 two marks | 5 | 4 | 3 | 2 | 1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Step | 100 | 82 | 70 | 80 | 66 | 74 | 72 | 68 | 64 | 60 |
| 100γ | 0 | 47 | 49 | 52 | 53 | 59 | 62 | 66 | 70 | 73 |

For the second region there is a single mark in classes 1…7 and γ=.55. Use the rate-39 test at 60 throughout class 8. No second test is needed. In either region the distance price for M uses the minimum of its class and 7. If the additional mask is distinct, marking it leaves **all** 496 ordinary columns for the second tests since its primary count is zero. The two-mark counts are at most 12 and 16 for classes 7 and 6.

Use the translation estimates and first determinant of rowschur.md. To check the remaining determinant write x=.525t, r=1−xf, η=γ/(1−γ) and let Q select n=1 or 2 marked rows. At each support-envelope rate p≤.2625 set J=ηQ((I−2ptV)⁻¹−I)Q. Then

    λmax(J) ≤ k = ηxf/r,
    tr J ≤ η n(xh+x²q/r),     tr J² ≤ η² x² n q/r².

For n=1 also use k≤η(xv+x² min(q/2,f²)/r) in the sense of taking the smaller upper bound. This follows from the paired spectrum of QV²Q and the absolute operator norm test. For every eigenvalue y≤k<1,

    −log(1−y) ≤ y + (−log(1−k)−k)y²/k².

This is the power series on [0,k] and the bound y+y²/2 for y≤0. When J is positive semidefinite for a single mark we can also use the straight chord between 0 and k. Taking the better bound gives the extra term in marked(). The inverse estimate has denominator 1−k and uses nα for the projector mass. No positivity of a two-row compression is needed.

Run [pairedshape.py](pairedshape.py) after the earlier scripts and the checks in open12.md. It sums each region and grade separately, including the lower price for the moderate bucket where the variance gain is unavailable. It verifies the upper exponential at each rounded negative log and the final two rational inequalities.

## Averaging the costs without any matrix cutoff

Here is a sufficient **replacement** for both matrix tests. This also specifies an outstanding scalar expectation whose proof would price them. For any fixed sign class, ordered choice of marks and tilt, let Bᵢ be the actual log expectation of exp(t cᵀCᵢc) on the independent mask rows, retaining the designated marked events only and any paid clip. May use any upper bounds on these logs. Let bᵢ be the corresponding table price, including the negative marked-event cost but excluding the scalar grid terms, multiplicities and traces. A zero sign expectation contributes nothing. A plane failing the projection tests may simply be left unclipped when computing Bᵢ. C₀ and its price use only the M-retained data. Define

    D = max(0, max over the finite choices of (B₀+B₁−b₀−b₁)/(2t)).

There is no upper constraint on a matrix in this version. The required new trace comparison is the old one with **a₁ replaced by a₁+2D**. This single positive-part charge acts on the full exterior. It need not be independent of either trace. Its positive weighted tail is unproved.

Indeed subtract B₀−b₀ inside the M square and add it inside the other square before the Cauchy inequality. This shift is known at the M marginal. The first bound on the M side then costs exactly b₀ after integrating the sixteen low factors by their uniform bound and pricing the remaining signs. The other side pays at most b₁+2tD on the true exterior. Hölder from zero at .096 applies after the shift. In particular a saving in one sign price can compensate a loss in the other at the **same** earlier observations. [PairedTilt.lean](../PairedTilt.lean) checks this finite-measure step in paired_marginals and paired_price. Their hypotheses are domination against every exponential of retained data, compatible projections and nonnegative weights. Neither theorem derives the analytic mask or setup estimates.

## Numerical diagnostic

[shapeinputs.py](shapeinputs.py) uses NumPy to generate [shapeinputs.csv](shapeinputs.csv) from the 63 nonzero records of the [paired experiment](../paired/README.md), including replacements and the unchanged repeat. It verifies the stored L3 response from the recorded masks and checks the weighted quadratic form before each diagonal shift against the direct squared norm. It also reconstructs the unit vector in physical coordinates to verify the projector entries and fourth sum. The four Fourier indices in a block differ by 32. Use the inverse transform on an evaluation vector when determining positions 126 and 127.

    VECLIB_MAXIMUM_THREADS=1 python3 -B shapeinputs.py /absolute/path/to/runs > new.csv

For the five-row variant add `--fifth` to generate [shapeinputs5.csv](shapeinputs5.csv). The two six-row layouts have arithmetic checks only. The recorded controls use their actual binary values. They are not samples from the B₂ replacement law. [shapecheck.py](shapecheck.py) checks the rounded profiles against the caps. In each of the two recorded layouts all 63 second matrices violate the older common tr V²≤350 condition and all 126 matrices satisfy their respective rows above. These ceilings were chosen with access to these diagnostics. The samples are correlated and do not give a bound on the mass of excluded histories for any input.
