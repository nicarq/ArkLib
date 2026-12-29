# L3 with the response digits in their actual columns

Use the eleven complete donor rows in [variant.md](../rank/variant.md), its input family and zero query. Replace the response part of [weighted.md](weighted.md) by this argument. With the [full image projection](../rank/fullrank.md), the earlier trace and frequency estimates of [projection.md](projection.md) still give

    Pr[reaching L3 with admission below 1/40] < 2⁻¹³⁶,
    exhaustion f r 3 < 2⁻¹³⁶.

These are written estimates. [scatter.py](scatter.py) checks the new prices, in addition to the cited checks. This proof uses no changes to the experiment. It uses the stronger projection in place of the previous 32-column assertion. More generally the response calculation requires only eight groups with independent T₂ grids in each group at fixed X₂ and earlier data. The separate earlier estimates for the family are still needed in the conclusion.

## Price before the opening

Use the actual indexing of [columns.md](../columns.md). Put k=171i mod 512. On the T₁ donor comparison define Xᵢ as all the donor letters of cells k and k+512. Write Lᵢ, Mᵢ, Hᵢ for the paired energies of the three digits in this indexing, with weights 1,2,2,2 as in [earlier.md](../l3/earlier.md). The contribution at j is

    zⱼ = Lⱼ + Mⱼ₋₁ + Hⱼ₋₂.

All indices on this line are cyclic. The 512 blocks Xᵢ are independent on the comparison, and each triple can have arbitrary internal dependence. The non-donors, prospective masks and endpoint are fixed in this step.

Use the same norm bins as weighted.md, with N the upper weighted mean-donor norm in a finite bin. Let a be .48 through 13000, .44 through 14500, .40 through 16000 and .36 through 17000. At a column with n images use

    F(n,b,x) = (E_T 1{T≤tₙ} 2^(ab C(T+x)))^(1/b).

Here T is the physical energy of n independent radix-16 image cells. Use the actual T₂ comparisons, upper-frequency price C and cutoffs of [tiles.md](../l3/tiles.md) and [spectrum.md](../l3/spectrum.md). First use Markov at exponent a with factor 2^(−.975·512a), then Hölder across eight groups, so b=8. Under the full projection take eight equal groups of whole tiles. This gives the product of the F at x=zⱼ+oⱼ+σⱼ, with the opening and binary allowances of tiles.md. The joint T₂ density is at most 1.001. At the 88 donor openings also impose T+oⱼ≤t₅ as in [early.md](early.md), then drop the T≤t₄ test there and increase b to 16 by the probability-space norm inequality. This applies the power to the entire integrand including its indicator.

Now use the prospective L2 comparison and the T₁ grid as in weighted.md. Apply the common mask exclusions and H truncation described below. Keep the actual non-donor opening contributions for now.

## Removing the donor openings

Use the endpoint and likelihood argument of early.md with a different protected face. Take [448,512) or its surviving half for a low Boolean axis. For a sole Boolean coordinate with index and surviving bit (6,0),(7,0),(8,0),(9,1) use respectively [256,320), [256,320), [96,128), [960,1024). Each has at least 32 live positions. For each live k, all three destinations (3k+d) mod 512 are at least 240. Thus the responses in the 88 donor opening factors are fixed when varying the face. The computation in endpoint() gives the same exclusions as early.md.

Freeze every donor coordinate outside this face. Apply Hölder with power 8 on the 88 factors and p=8/7 on the others. In the former integral use Cauchy on the density of the eleven openings, paying the common bound below 1.001 from endpoint(). The independent field comparison extends to the radix-16 grid with the included density. The remaining power is exactly 16, so each of these factors becomes F(5,16,zⱼ+224) by the augmented cutoff. This calculation uses no independence of an opening from other response columns. These factors are constant on the live face. Move them under the p-norm and apply Jensen on the outside coordinates. This leaves the p-norm of the product on the full donor grid. All other factors still use b=8.

## A cyclic product of three arguments

For a fixed cut order the indices from 0 to 511 starting at the cut. Omit the first two factors of the product in this order and take power 512/510 on the remaining factors. The geometric mean over the 512 cuts recovers the original product. Use Hölder over these cuts. In a cut integral put q=p·512/510. Integrate Xᵢ in forward order. It occurs as the high digit of factor i+2, the middle digit of i+1, and the low digit of i, ignoring omitted factors. Use Hölder weights q/16,q/2,q/4 respectively with any unused weight on one. Their sum is below one. For a given retained factor this first takes its high norm, then its middle norm, then its low norm. Each operation leaves the resulting quantity to power q. Averaging the cuts and taking the outer root removes that power. The resulting upper bound is the product over all columns of

    [E_L (E_M (E_H F(n,b,x+L+M+H)^16)^(1/8))²]^(1/4).

The expectation symbols now refer to the separate digit marginals. At ordinary columns x=oⱼ+σⱼ, at donor openings x=224. This derivation never requires three independent digit planes from one raw input.

## Three marginal estimates

**High.** Use the mask bound K≤5000 of [shift.md](../l3/shift.md). At fixed other data the two weighted raw responses have form v+Y, where ‖v‖≤N and Y is centered subgaussian with matrix proxy Σ satisfying

    tr Σ ≤ R = (85/4)·2·11·224·2·31,    ‖Σ‖ ≤ L = 85·5000.

These are the same linear maps and proxies as in shift.md. For 0<s<1/(2L), linearizing the square with an independent standard Gaussian gives log moment at most

    −log det(I−2sΣ)/2 + s vᵀ(I−2sΣ)⁻¹v
    ≤ s(N²+R) + s²L(R+2N²)/(1−2Ls).

Use the power series and tr Σ²≤LR. For t>0 choose s=√t/(√(L(R+2N²))+2L√t). Consequently outside mass exp(−t),

    ‖v+Y‖² ≤ N²+R+2√(L(R+2N²)t)+2Lt.

Extend the high digit off passage by clipping floor((x+136)/256) to [−8,7]. If its absolute value is i>0 then |x|≥256i−136. For each positive a' in higher() upper bound the high energy by the last norm bound plus 448 times max(0, max₁≤ᵢ≤₈ (a'i²−(256i−136)²)), divided by a'. Take the minimum. Evaluate at t=.693148j for j=1,…,163, rounding upwards. Clip the paired energy at the last bound, paying 512·2⁻¹⁶³ on the marginal of the actual bin. The clipped value is stochastically dominated by the discrete law with weights 2⁻ʲ and the final tail added at j=163. No later indicator is kept when using this comparison.

**Middle.** For one of the two response cells let W be the weighted middle energy alone. Under the m=11 support and autocorrelation tests of earlier.md,

    E W ≤ 5084,    E(W−5084)² ≤ 833000.

Use that note's Fourier calculation on f=d₁²−21.5. The same upper bounds apply to the Fourier sums and residues as verified by check_moments(). The zero coefficient of f² drops from 756.5 to 378.25. Thus the second moment upper bound drops by at least 416·378.25 from 990000. The center moves down by 4816. For increasing convex functions with nondecreasing second derivative one can replace W by the two-point law of mean μ=5084, variance V=833000 and upper endpoint e=14336. Its other point is μ−V/(e−μ). Use the quadratic majorant of earlier.md directly on [0,e]. Apply this twice, since the two cells in the middle argument use independent donor letters.

**Low.** As in earlier.md, the image modulo 16 contains all even vectors. Condition on the parity vector. Use independent even digits for an upper bound on the energy for increasing convex tests. Again use the two independent cells. The even square law comes from propagate.even_cdf.

## Numerical enclosure and return to the earlier measure

At each x on a grid of width 50 use propagate.kernel with tilt ab, then the power 16/b, the high distribution and an upward eighth root. For this increasing function U, use the upper quadratic spline of propagate.py, also with step 50. Its knot values are y+slope/2. In units of one grid step the next value is the current one plus slope+bend, and the next derivative is slope+2·bend. Each starting value dominates U at the next grid point, and bend is nonnegative and nondecreasing. The two-point middle replacement therefore applies. The resulting expectation squared is increasing and convex, so the low replacement applies. Round the comparison atoms up **after** these replacements. The checker averages the rounded values, then takes an upper logarithm divided by four. The powers, roots and final inequalities are bounded with integers and fractions.

The constant part is 88 donor-opening prices plus 32 ordinary five-image prices with binary allowance and 240 without. The other 80 five-image and 72 four-image prices depend only on the original non-donor openings. Use the convex majorants and opening integrations of [basis.md](basis.md) with t=.57, and the pair-preserving T₀ variations of weighted.md. The maximum in the norm bin still refers to the same 512 pairs before the permutation. Thus after dropping the bin indicator or retaining its one-pair consequence, **exactly the old per-bin weights** of weighted.bins() suffice. The new price at each finite upper endpoint beats the required exponent by more than ten bits. The overflow bin still uses its probability bound alone.

Charge 2⁻¹⁴⁷ for the full comparison and the common mask, endpoint, Fourier, earlier opening, high and retry exceptions in error_sum(). The displayed total below .829·2⁻¹⁴⁵ includes an extra allowance for 18 bins of cost 2⁻¹⁵¹ each. For the family use instead the explicit weighted main sum of [projection.py](projection.py) with its existing 2⁻¹⁴⁵ outside allowance. The script still proves the final sum below 2⁻¹³⁶. The fixed-family estimates of the earlier T₀ variation and the weighted sum are independent obligations for a different input.
