# A third-stage test with no realized low response cells

Use [the unmodified fresh law](outputlaw.md). For every fixed input and ordinary query the following is a sufficient remaining hypothesis for the third field.

    Pr_fresh[three successes and min(B₀,B₁₂₆) > 39/40] ≤ .967·2⁻¹³⁶.

Either score can be used alone. Both remove **all 1024 low response energies** and all openings from the score. B₁₂₆ also removes the 126 fixed T₂ images. Both scores still read the true middle and high response planes, and the true success event is unchanged. A low-plane price is computed before the L2 masks. It uses a table on eligible inputs and otherwise can depend on X₂. In particular, neither an input rank test nor a universal small value of this price is presumed. The remaining displayed estimate is open.

## One joint penalty

For a response cell p let Dₚ be its packed low-digit energy, with weights 1 at indices divisible by four and 2 elsewhere. Apply the low digit modulo 16 to every prospective response, even on failures. This agrees with [Stock.digit](../StockSource.lean) on passing paths. For x=(Dₚ−4816)/1000 use the polynomial

    f(x) = (a x + b x² + c x³ + d x⁴)/10000.

The four coefficients for B₀ are (60,100,80,16), and for B₁₂₆ are (60,130,105,22). Work with this single signed penalty throughout. Budgeting four simultaneous power bounds would lose the gain.

Partition p into [the eight cohorts](mask.md) p=(448+128r+l) mod 1024 for fixed r and 0≤l<128. Split cohort r=4 at l=64. For one part I of size n=128 or 64 write F for the **average** of f(x) over the part. We construct a pre-draw upper price u for F, with explicitly charged failures. The fee to add to a score is Σ_I |I| u_I /512.

## Table from separate raw marginals

Fix the returned root mask before setup, or use the first fresh root draw as here. In a cohort use 7+5 if there are at least 7 nonzero earlier fixed rows t<65 and 5 later rows 65≤t≤108 containing a whole active T₀ product, all with t≡r mod 8. Similarly for 4+4 and 2+2. One can instead use 12 individual full marginals of [marginal](marginal.md) in this residue. Decide which comparison and which indices to use from the input, query and root mask alone, before observing setup. Use the following upper bounds for F in units 10⁻⁴. Each line gives the moments i for 128 and 64.

| Comparison | i | B₀ | B₁₂₆ |
|---|---|---|---|
| 7+5 | 30,32 | 971,1425 | 1264,1889 |
| 4+4 | 28,28 | 1416,1880 | 1911,2476 |
| 2+2 | 20,20 | 4737,5975 | 6308,7625 |
| 12 | 20,22 | 4497,5609 | 5729,7573 |

To justify these numbers translate every response residue by eight. The test for one cell then uses Σᵢ wᵢ(2(yᵢ−8)²−43)/2000 as the polynomial argument, yᵢ in [0,16). This has nonnegative Fourier coefficients by [dyadic](dyadic.md). The same holds for the polynomial, its average and its i-th power. The actual translation introduces only phases. Since i is even the final test is pointwise nonnegative. Discard success indicators when taking the moment over prospective masks. Apply the modewise comparisons of [bipartite](bipartite.md) and [mask](mask.md). In particular for 7+5 use Cauchy between lists (6,4) and (8,6). No two raw products outside a required cross pair are integrated as independent. The dyadic subgroup enlargement applies directly to this translated power by its nonnegative spectrum.

[lowcharge.py](lowcharge.py) takes each dyadic cell moment vector for Z=2D−9632 on the translated subgroup. With H=10000·2000⁴ form P(Z)=Hf(Z/2000). For j≤32 expand Pʲ against those moments. This needs degree at most 128. Binomial convolution over n independent cells gives the moments of ΣP, then sum over the valuation bins with their previous dyadic weights. For the two lists call the resulting i-th moment bounds V,W, identical for an even list. The checker verifies

    2²⁹⁶ VW ≤ (n H u)^(2i).

This gives mass ≤1.01²·2⁻¹⁴⁸ for each part and score on the good submeasure. The initial comparisons cost <2⁻³²⁰ for individual marginals and at most 65·44·2⁻⁴⁰⁹⁵⁸ for the cross pairs by [orbits](orbits.md). We need no estimate that guarantees the existence of any qualifying index.

## Arbitrary X₂

One can use the following pre-draw bound anywhere, including parts having no eligible indices. Hold X₂ fixed. For even i from 2 through 32 use

    u* = min_i (2¹⁴⁸ E_mask Fⁱ)^(1/i).

It costs 2⁻¹⁴⁸ by Markov since the minimizing i is chosen before the prospective draw. For an explicit formula using only X₂ modulo 16, let Rᵣ map a length-128 vector to the negacyclic products with the cells in I of X₂ row r. For a character h of the part take vᵣ=Rᵣᵀh modulo 16. For each of the 30 masks evaluate

    φ(v) = 2⁻⁹⁸ Σ_{S in initial colex segment} ∏_{j in S} cos(2πvⱼ/16).

Use the same complete blocks as in [highpair](highpair.md), multiplying by fixed cosines and taking elementary symmetric polynomials for unfixed choices. If Lᵢ(h) are the normalized nonnegative Fourier coefficients of the translated test above, the moment is exactly

    Σ_h Lᵢ(h) (−1)^(Σ hⱼ) ∏ᵣ φ(vᵣ).

This follows from [Stock.response](../StockSource.lean) and [Stock.laterMask](../StockSampler.lean) by averaging the signs first. Only frequencies supported on ≤4i scalar positions enter, by the polynomial expansion. The formula is finite but may be very expensive. We do not claim a small value on arbitrary prefixes. It provides a target for further estimates without retaining middle, high or image values.

A cheap deterministic bound is also available. In each cell and row take the sum of the largest 31 absolute coefficients. Sum over the rows and cap at 8 to obtain mₚ. Every low digit has absolute value ≤mₚ, since taking a centered residue modulo 16 cannot increase absolute value. Hence Dₚ≤224mₚ². For a nonnegative upper fee one may use the mean over I of the maximum of 0 and f((D−4816)/1000) over integers 0≤D≤224mₚ². For a part consisting entirely of structural zeros pay u=f(−4.816), the actual penalty at D=0. This is positive for both polynomials and for sharpone C. On all-zero X₂ the total fee is 2f(−4.816). Take the minimum of the deterministic, moment and any applicable table bounds. This involves a union charge for the two probabilistic options, with no lower bound on eligibility.

## Physical column charge

Use [columns](../columns.md). Column 3p mod 512 for p<512 receives Dₚ and Dₚ₊₅₁₂. The other two plane pairs come from their own physical locations. For B₀ take the unconditional table U of [spectralbill](spectralbill.md) and no primary images. For B₁₂₆ take the D recursion and 13-group fee of [highpair](highpair.md), retaining all 174 other images. Do not remove any secondary positions. Use the opening order of [open8](open8.md), with the [rawsix](rawsix.md) fallback for rows 16–28 and otherwise 14336 per plane when neither zero nor certified. Include the 224 binary cap in columns 80–271.

Before applying [sorttile](sorttile.md), remove both low values from each residual. For total low energy s of a pair put x=(s−9632)/2000. Their two arguments are x±t. Multiplying the sum of penalties by 10000 yields

    20000 f(x) + 2t²(b+3cx+6dx²)+2dt⁴.

A lower bound for the sum itself is therefore

    2f(x) − min(0,b+3cx+6dx²)²/(20000d).

This correction matters because the polynomial need not be convex. For each j=0,…,574 take the minimum of that bound over integers 0≤s≤28672 with ceil(s/50)=j, rounding down at UNIT scale. Call it pⱼ. Replace the column price C(n,y) by

    max_j (C(n,y+j) − pⱼ).

This is nondecreasing and upper bounds the actual price minus the pair penalty by subadditivity of ceiling. Its majorization and rounding now use sorttile unchanged. Add the previous group fee if applicable, divide by 512 and add the low-plane fee. The actual penalties need no independence from any other quantity.

## Accounting and replay

Use [Stock.third_of_draw](../DrawLaw.lean). Take P to be the corresponding exact scores with actual low and opening values. The B₀ exact test adds zero mass to the covered bound. B₁₂₆ uses the 13-group bound in highpair, alone, with mass below 2⁻¹⁴³. Charge the two opening exclusions in E at most 2·2⁻¹⁴⁶. In O charge both probabilistic low options for each score and part, and the initial exceptions. Even 36·1.01²·2⁻¹⁴⁸ + 2⁻³¹⁶ is below 2⁻¹³⁶/80. The step implication follows by the pair inequality and tile majorization. The name O in that theorem does not restrict its event type.

Run the prerequisite checks, then

    python3 -B lowcharge.py
    c++ -std=c++20 -O3 -ftrapv open8.cpp -o /tmp/open8
    python3 -B lowcharge.py /tmp/open8 /path/to/runs ...

The optional replay is specific to the saved seed-1, 30-variable drivers. Interpreting their evaluation vector as the Stock coefficients, the checker uses random and dig64 generator words at the first 32 locations of each native block to witness activity. It checks that the first 60 T₁ outputs are nonzero, sufficient to witness nonzero fixed earlier multipliers on those records. This diagnostic infers eligibility of an input-defined choice, it does not select rows by observing random outputs in the proof. There are 128 such records and 14 zero records. No conditional moment enumeration is needed on these cases. With the 7+5 fees on the former, and the actual positive 2f(−4.816) on the latter, both tests pass all 142. The maxima rounded up are .788261 and .973635. The parameters were selected with the help of saved data. These checks supply no estimate of the displayed honest-law probability.
