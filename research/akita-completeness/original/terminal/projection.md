# L3 with no remaining history test on one nonzero input family

> **Corrected L3 estimate.** Use [scatter.md](scatter.md) for the response and opening prices with [fullrank.md](../rank/fullrank.md). The weighted estimates below apply after this correction. The old co-located digit calculation has been withdrawn.

Fix **any** of the inputs of [variant.md](../rank/variant.md) and the all-zero ordinary query, before drawing the setup or any coins. In [the unmodified coefficient experiment](../Challenge.lean),

    Pr[reached L3 and admission at L3 < 1/40] < 2⁻¹³⁶,
    exhaustion f r 3 < 2⁻¹³⁶.

The budget below covers the small-admission event together with the remaining exhaustion on its complement. The result is a written proof with exact arithmetic checks. It includes the shared setup, original sampler and filter, and first passing proposal at every earlier level. It uses no new nonce, resampling step or new transmitted value. The input restriction is substantial. The proof gives no reduction from arbitrary inputs to this family.

Use the corrected [three-column calculation](scatter.md) through the multiplication of the opening and prospective-mask prices, with the bins of [weighted.md](weighted.md). Use the summation over the individual prices there, without imposing its stronger sufficient test for 2⁻¹⁴⁵. The rank and previous exceptional terms, including the first norm bin and (39/40)⁴⁰⁹⁶, cost less than 2⁻¹⁴⁵ together. It remains to sum

    Σ_{N>0} 2^(−m) Σ_{j<512} E* wⱼ(N),

before the density factors of weighted.md. Here N and m run over the last 17 bins, including the overflow bin. For one pair j, T=224 times its input energy in the mean-donor matrix of [shape.md](../l3/shape.md), and Λ bounds the operator norm there. Put D=N²/.2625. With R=T the weight is

    wⱼ(N) = exp(−(D−T−T log(D/T))/(2Λ)),

using 1 if T≥D and the limiting value at zero. All logarithms below are natural. The only consistency cell that could change under the j-specific variation is bounded **deterministically** throughout. The weights and trace tests therefore need none of the readings that change in that variation. The extension to a nonpassing L1 proposal uses the two balanced low digits and the full final integer quotient, without requiring a range test. The crude finite trace bound on passing proposals in weighted.md need not be used on that extension.

## Inputs and the cost of an exceptional trace

Use [raw.md](raw.md) and [fixed.md](fixed.md) for the comparison at this particular j. Keep the words for the 24 Z₁ cells, their root suffix, and a fresh L1 mask proposal. The additional charge for the initial quotient and upper grids and final field-to-digit extensions together is at most 1.001. The independent-opening substitution has its own factor 1.01 and additive error 2⁻¹⁷⁸. These are applied to bounded tests before any exponential moment estimates.

At j=192,…,223 add the worst possible cell from fixed.py to the fixed part, regardless of the consistency value. Its caps on a single squared Fourier evaluation, the sum over a quartet and its squared norm are respectively 818006, 818745 and 14336. The remaining random cells of rows 14,15,29 then have the ordinary bounds of fixed.md, since at most three independent grid cells and a binary cell remain. In particular **no consistency masking assumption is needed**. This gives the following total fixed caps on rows 12,13 and the possible extra cell.

| Quantity | Bound |
|---|---:|
| Single frequency on j=128,…,159 or j=192,…,223 | 1,440,000 |
| Single frequency on the other 448 pairs | 1,120,000 |
| Quartet sum | 1,485,000 |
| Energy before multiplying by 224 | 36,000 |

The remaining contributions from rows 14,15,29 have log moments at most 11,24,214 at the respective tilts 1/8000,1/8000,1/128. For a compression upper product the fresh prefix is integrated **after** the Z₁ bounds, which are uniform in it. Rows 22 and 23 have at most three nonzero independent digit cells in the pair. Indeed their four T₁ indices are floor((1024r+p−15808)/128) with r=22,23 and p=j,j+512, including at least one zero index in 60,…,64. The nonzero ones are distinct and separate from the row-29 and donor readings. The 22 mean cells cost 22·56 in energy.

Use [the low and middle plane comparison](../l3/damping.md). On the good mask sets the eight low cells have joint density at most (1+2⁻²⁰⁰)¹²⁸ against the independent grid. This holds conditional on the other Z₁ cells by disjoint words, with the earlier masks and translations fixed. Their energy plus that of the three independent image cells and the random part above has log moment at 1/128 at most 16·42.8+1. Thus it exceeds 104000 with probability below 2⁻¹⁷⁰. Bound the eight middle cells by 8·14336 deterministically. The high cells have energy below 15000 except at another cost 2⁻¹⁷⁰ proved below. Adding the fixed and mean terms gives T≤62000000. The mask exceptions are counted separately. Neither an earlier selection indicator nor the trace test is used to infer independence.

## Fourier coordinates

For n odd let ω=exp(πin/128), let S(n) be the sum of all 60 squared physical evaluations at ω, and let H(n) sum S over n+64e for e=0,…,3. Use the deterministic replacement above when necessary. It suffices to take

    Λ = max(1.8 max S, 1.125 max H).

Indeed in any quartet the two-by-two spectral matrices of shape.md are bounded by S times the identity. With s=Λ/1.8, all S≤s and their sum is at most 1.6s. Compression by the square root of 2I−J/4 is positive and linear in the four scalar entries. The largest eigenvalue is convex and increasing in each. The extreme case is therefore (s,.6s,0,0) up to permutation, by maximizing on the slice of total 1.6s. On the two active coordinates the diagonal is (1.75s,1.05s) and the off-diagonal has square .6s²/16. The largest eigenvalue is 1.8s.

Let q=1 for a single frequency and q=4 for a quartet, solely in the following moment calculation. In either case use the transformed real coordinates of [fixed.md](fixed.md). In the quartet case use twice each of the four complex subsums at a fixed residue of the index k modulo four there. This orthogonal change preserves the squared norm. Each pair of real rows has squared row norms 112, with zero cross terms, and distinct pairs are orthogonal. The sum of the absolute coefficients in **any unit real direction of one pair** is at most 114/√q. Indeed k and k+16 differ by a quarter turn. The sum is bounded by (16/√q)√2 Σ|bₐ| with the four bₐ of fixed.md.

The mean −1/2 vector has transformed norm per pair ≤μ/√q with μ=57. At q=1 and n=3,5,…,127 use μ=17. The exact magnitude at q=1 is

    |Σ bₐ| |sin(nπ/16)| / (√2 sin(nπ/256)).

Use conjugacy for the other roots. The assertions for every n are checked using the rational enclosures of certificate.py. A cell of independent raw uniform radix-16 digits therefore has log moment for its squared evaluation at 1/c at most

    q log(c/(c−4760)) + μ²/(c−4760).

This follows by integrating the centered directional bound with variance 2380 against a standard Gaussian in 2q dimensions. Use this price eleven times for the low and image cells, and add 22μ²/c for the mean cells. The random opening and suffix price at 1/c is bounded by 8000/c times the log price at 1/8000 by convexity. All c used exceed 8000.

## The eight high cells

Concatenate their 1024 raw response entries divided by 256 into a real vector Y. First hold the L1 masks fixed. In each centered 32-bit T₀ word the ten low digits are independent, with directional variance proxy 21/4 per digit by binary expansion. The last digit lies in [−2,2], hence has proxy 4 about its mean by Hoeffding. The concatenation of low and top has proxy 21/4+4 by Hölder and Cauchy, even when the top is dependent on the lows. Distinct words are independent. Each output residue has eight rows, each with 44·31 signed entries, on raw sites disjoint from the other residues and columns. Its squared operator norm is at most this block's squared Frobenius norm. Thus Y around its conditional mean has scalar proxy ≤(37/4)·8·44·31/256² < 1.55.

Conditional on the supports and earlier fixed terms, this mean is a **single linear map of all L1 signs**. Its squared Frobenius norm is at most

    31(352·32 + 70·32 + 4·2048)/256² < 10.3.

There are 352 full T₀ source cells for these eight columns. Each site's mean has modulus ≤1/2, including the top, whose four possible values at fixed lows have mean ±1/2. Each shifted 128-site slice therefore costs at most 32. There are at most 70 occupied fixed response cells, counted directly from variant.md. Each is supported at one residue modulo 32 with entries of magnitude at most two. Even eight hits per slice suffice. The four possible root suffix slices use magnitude ≤4. These counts are over input cells. Each contributes 31 sign columns, with the same columns reused between outputs. Summing squared entries counts this reuse exactly.

For an event of fresh-mask probability at most 2⁻ᵇ use Hölder with exponent h≥1 on the mean. At fixed supports it supplies the conditional probability to power 1−1/h and multiplies the sign covariance proxy by h. The Gaussian determinant bound below is uniform over supports. Average their conditional probabilities to that power by concavity, giving 2^(−b(1−1/h)). At h=1 use one. This step retains the dependence of the grade on those very signs.

For the trace test take h=1 and no Fourier transform. At tilt 1/25 the log moment of ‖Y‖² is at most

    [log(25/(25−23.7)) + 1023 log(25/(25−3.1))]/2.

Indeed the scalar part of the proxy is 1.55I and the positive sign part has trace ≤10.3. At fixed trace, the sum of the convex negative logs is largest with all additional trace on one coordinate. This proves the claim by the directional Gaussian comparison of shape.md. The chance ‖Y‖>69 is below 2⁻¹⁷⁰. The last integer quotient floor((x+136)/256) differs from x/256 by at most 17/32. Rounding thus adds at most 17 to the norm, and packing squares it with factor at most two.

For the Fourier price the two proxies become a scalar ≤174 and an additional trace ≤1154h by the row norm 112. The squared rounding error after transformation is at most 8·114²(17/32)²≤30000. For 2(174+1154h)<t<c use the vector inequality

    ‖v+e‖²/c ≤ ‖v‖²/t + ‖e‖²/(c−t).

The resulting log upper bound, **including** the grade probability, is

    [log(t/(t−348−2308h)) + (16q−1) log(t/(t−348))]/2
        + 30000/(c−t) − b(1−1/h) log 2.

Use the least of the verified bounds. Up to this step the other plane prices are uniform at the fixed masks in the grade. The only mask integration they need is this one.

## The eight middle cells

Use successive good sets of damping.md with grades g=8,20,45,100,180. Assign a mask to its first successful grade. The mass in a grade is at most 2⁻ᵇ where b is the preceding g, or zero for b in the first row. Outside the last good set pay 2⁻¹⁸⁰. For one residue divide the eight sites into groups of size r, with k=8/r.

| g | b | r | k | β |
|---:|---:|---:|---:|---:|
| 8 | 0 | 4 | 2 | 1.018 |
| 20 | 8 | 4 | 2 | 1.081 |
| 45 | 20 | 4 | 2 | 1.291 |
| 100 | 45 | 2 | 4 | 1.212 |
| 180 | 100 | 1 | 8 | 1.325 |

For real t, expand the positive test exp(t d₁(x)) on the cyclic group of order 256. The middle digit d₁ is constant on sixteen-site intervals and visits the consecutive values −8,…,7. At nonzero frequency a of magnitude at most fourteen, the modulus divided by the zero coefficient is

    |sin(πa/16)| |sinh(t/2)| /
       (16 |sin(πa/256)| √(sinh²(t/2)+sin²(πa/16)))
    ≤ |t|/(32 |sin(πa/256)|).

This is the geometric sum formula twice. The numerator divided by the square root is maximized at absolute sine one and then equals |tanh(t/2)|. At all other frequencies the ratio is at most one by positivity.

In a group of r sites take slopes tᵢ and let L=Σ|tᵢ|. For support size i>0, the absolute relative contribution of frequencies of total magnitude at most fourteen is bounded by

    binom(r,i) (L/r)ⁱ [Σ_{a=1}^{14} exp(−αᵢa²)/(16 sin(πa/256))]ⁱ.

Use the characteristic bound of damping.md, then sum both signs of each frequency and apply the elementary symmetric mean inequality. The table's β makes this at most (βL)ⁱ/i! for every i. Thus the relative factor is at most exp(βL)+exp(−25.8), using the residual estimate there. The base is the product of the individual zero coefficients, precisely the independent uniform-digit moment. Separate the k groups by Hölder inside each residue, multiplying the slopes by k and taking the kth roots. This leaves β unchanged and multiplies the centered variance proxy by k. Across all middle cells the residual costs at most 128 exp(−25.8) in log. Together with the low-plane density error, .002 more than covers it.

For the transformed pair, the extra log price of a linear test at vector v is at most 114β‖v‖/√q. The q transformed pairs use disjoint residues and are independent at fixed masks. Integrate the bound at v=√(2/c)G for a standard two-dimensional Gaussian G. At fixed radius R the mean contribution averages over the angle to at most exp(μ²R²/(2qc)), by the power series for the average of exp(a cos θ), bounded by exp(a²/4). Set

    δ = c−4760k−μ²/q > 0,    x = (114β)²/(qδ).

Changing the radius by √(δ/c) and completing the square bounds the moment for one pair by

    (c/δ) [1 + √x exp(x)(√π + 2∫₀^√x exp(−s²) ds)].

For the last term use the lesser of √π and 2√x (1−x/3+x²/10), by integrating the second-order Taylor upper bound. Both are increasing in x in the weak sense. The checker rounds x upwards and uses √π<1.773. The log price for the eight cells is 8q times the resulting upper log plus the shared .002.

## Summation

For each n use the single-frequency bound and for each quartet the quartet bound. There are 64 and 16 respectively after conjugacy. On the trace test the numerator D−T−T log(D/T) decreases with T. Replace T by 62000000. Divide by twice 1.8 or twice 1.125, respectively, and call the result A. If W denotes the corresponding squared evaluation sum, use

    exp(−A/W) ≤ exp(−2√(A/c)) exp(W/c).

Taking the sum over the 80 alternatives bounds the maximum. For each grade, bin and alternative independently choose the best c among the checked even thousands between 20000 and 130000 with c>4760k+μ². No data-dependent choice of a moment is made. The fixed cap contributes its value divided by c to the log. The remaining terms were bounded above, retaining the mask event in the high-cell expectation. Multiply by the bin price, then sum over j and the bins. This uses the full weight multiplication of weighted.md.

Run [projection.py](projection.py) after the earlier checks. The main sum is below .14·2⁻¹³⁴. For the j-dependent raw and trace exceptions the checker even charges all 18 bins separately. Including comparison factors and the earlier 2⁻¹⁴⁵ budget gives less than .16·2⁻¹³⁴ < 2⁻¹³⁶. The calculation uses integer square root bounds, rational interval trigonometry, outward exponential and logarithm bounds and downward rounding of the final bit prices. Printed decimals are diagnostic only.
