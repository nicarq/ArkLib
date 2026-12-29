# Realized nonlinear low and middle price with separate T₁ marginals

Use the unmodified stock law of Challenge.lean and the notation of l3/earlier.md. For the selected L2 response let Dₚ and Mₚ be respectively the weighted first and second digit energies of physical cell p before pairing, so Wₚ=Dₚ+Mₚ. At column j of X₃ sum Dₚ over p = 171j mod 512 and p+512. Sum Mᵣ over r = 171(j−1) mod 512 and r+512, using columns.md. These give D and M. Let Eⱼ be any upper bound on all other physical energy at that column. It must include the high digit pair from 171(j−2) mod 512, all actual T₂ and O₂ contributions and the actual binary contribution (or 224 in columns 80 through 271). This note prices the realized D and M jointly with a **nonlinear test** on E. It leaves the probability of failing that test unpaid.

Fix a line from the table. For each cohort of mask.md use the indicated hypothesis before any draws on which that comparison depends. The first line is orbits.md, x+y lines use the complete earlier-later cross pairs of bipartite.md, and m×d means m disjoint groups each admitting the d-product grid of mask.md. Distinct groups require no joint law. As there, use a common good submeasure and marginal density ≤1.01 in each comparison before L₂ mask selection. Such a field-grid density works through d=6. Outside any exceptional mass of the hypotheses, the joint probability of reaching L3, meeting the indicated E test and exhausting the 4096 attempts there is below 2⁻¹⁴³. For the dense example of bipartite.md (every native entry nonzero, any query, any rank) the 7+5 line includes the full cost of those hypotheses within 2⁻¹⁴³.

| Hypothesis | x | y | u | v | E cap | A | B |
|---|---:|---:|---:|---:|---:|---:|---:|
| two products |4110|4470|901|901|6000|394|0|
| 2+2 |2693|2797|901|901|9500|590|0|
| 4+4 |1771|1864|613|811|13000|926|951|
| 7+5 |1674|1776|573|771|13500|1020|1023|
| 6+6 |1581|1692|536|733|14000|1075|1123|
| 2×5 |1055|1201|373|586|17000|1803|1732|
| 2×6 |975|1145|334|535|17500|1881|1881|
| 4×3 |1207|1329|420|624|16000|1474|1522|

The E cap is sufficient in every column. More generally choose common nonnegative integers A,B, even after seeing E. With base of frontier.py and integer Eⱼ rounded up as needed, it suffices that

    meanⱼ base(Eⱼ,A,B)/10⁹
    + (A/100)(7x²+y²)/(8·9520²)
    + (B/1000)(7u+v)/8000 ≤ 39/40.

Extend the price table by 512 past its end. The table's cap check uses A,B as printed. Both checks concern only E, with no tests on the realized lower planes.

## Pointwise combination

On a cohort let n=128 except for the wrapping cohort which uses its two halves of n=64. Write x,u for the ordinary bounds, replacing them by y,v for the halves. The estimates, each with mass cost ≤1.01²·2⁻¹⁴⁸, are

    meanₚ (Dₚ−4816)₊² ≤ x²,
    meanₚ ((Mₚ−6048)₊/8736)² ≤ u/1000.

The first follows from orbits.md by the triangle inequality with shift 112, or from bipartite.md. For m×d apply the same argument as the latter with the d independent sums of m masks from mask.md. This replaces the three tail coefficients therein by Pₑ(m)^d. The extra checks in frontier.py use moments 78,95,63 for n=128 and 82,96,66 for n=64 in order. The second bound for u=901 is deterministic by Mₚ≤14336. The remaining cases follow below.

By convexity, averaging paired normalized positive squares is bounded by averaging on the 1024 physical cells. Seven cohorts have length 128 and the split cohort has two halves. In particular the average of ((D−9632)₊/19040)² is at most (7x²+y²)/(8·9520²), and that of ((M−12096)₊/17472)² is at most (7u+v)/8000. For C of l3/review.md the pointwise inequality is

    C(E+D+M) ≤ base(E,A,B)/10⁹
             + (A/100)((D−9632)₊/19040)²
             + (B/1000)((M−12096)₊/17472)².

Indeed round each of E,D,M up to 50 on the left. For the subtracted terms use the smallest nonnegative integers in the D,M bins, rounding each penalty down in the table's units. Maximize the difference over all bins through 28700 for each plane. This is exactly base. The resulting average price bounds the rejection probability of one fresh L3 proposal. Under the displayed test, all failures cost at most (39/40)^4096. The union needs at most 18 RMS events. The last probability check of frontier.py includes also the 60 root and 60·44 pair exceptions of the dense example.

## Harmonic squares

For c=(28,7,3,1), L(x)=Σₕ cₕ cos(2πhx/256)/39, the envelope check of cosine.py gives d₁(x)² ≤ 27+39L(x+128). Put Cₚ=Σᵢ wᵢ L(xₚᵢ+128)/224. Thus the second positive-square test follows from meanₚ Cₚ² ≤ u/1000. For t>0 the test exp(t Σₚ Cₚ²) translated to remove 128 has nonnegative Fourier spectrum by multiplication and the exponential series. Use mask.md for m×d with list of summands (m,…,m) of length d, and bipartite.md for x′+y′ with the corresponding even list (x′,y′), reducing 7+5 to 6+4 by discarding one row on each side **only for this estimate**. Consequently before the two 1.01 factors we can bound this exponential on independent digit grids each acted on by a sum of as many masks as its list entry. Call their total output Y. There is no shift in this estimate.

At fixed summed masks let Cₕ=Σᵢ wᵢ cos(2πhYᵢ/256)/224 for one cell and C=Σₕ cₕ Cₕ/39. Independence over cells holds here. The grid expectation of the exponential is bounded by

    (1+(exp(t)−1)V)^n,  V=(Σₕ cₕ √Vₕ/39)²,

where Vₕ upper bounds E_grid Cₕ² and can be capped at 1. Use convexity on C²∈[0,1] and the triangle inequality in L².

Let sδ=Σᵢ wᵢ wᵢ₊δ with indices modulo 128. Use Vₕ=min(1,s₀/224²+Oₕ) where Oₕ sums over i≠j with weights wᵢwⱼ/224² the average of the two absolute characteristic bounds for h(Yᵢ±Yⱼ) in mask.md. This bounds E_grid Cₕ² by the cosine product identity. Each such characteristic bound is the product of the G-cost factors there over **independent** summed masks. For each integer k tried, triangle inequality in Lᵏ over these masks yields

    ‖Oₕ‖ₖ ≤ Σ_{δ=1}^{127} sδ/224² · (∏_{m in list} min(1,J_L(m,k,h)))^(1/k),

where L=min(8,128/gcd(δ,128)). Use the cyclic trace computation for J_L from mask.md with exponent k in place of n. All raw arguments are ≤4·4·6=96. Trial support tilts may vary with k,m,L. We use the upward power helper of l3/certificate.py with the same positive arguments as cosine.py.

For 0<r≤1 let Oₕ*(r) be the decreasing quantile. By Markov it is bounded by the minimum of 1 and the last display times r^(−1/k) over all tried k. Evaluate all these bounds at r=2^(−j−1) on each interval (2^(−j−1),2^(−j)] for 0≤j<900. Use V=1 in the remaining tail. It is valid to align the four quantiles on this same variable r. Indeed the polynomial (1+(exp(t)−1)V)^n in the four variables √Vₕ has nonnegative coefficients. In each monomial the expectation of the product of nonnegative powers is bounded by the integral of the product of their decreasing quantiles, by integrating the intersection probabilities of superlevel sets and bounding each by the smallest marginal probability. No independence of harmonics or of displacements is used.

harmony.py rounds roots and successive factors 2^(1/k) upward at scale 10¹⁰. It sums the dyadic bounds and checks after multiplication by exp(−tnu/1000) a value ≤2⁻¹⁴⁸. The code uses t in tenths and computes the smaller verified cutoff before rounding to thousandths. Run python3 -B harmony.py and python3 -B frontier.py alongside the other universal scripts, assertions enabled. These are arithmetic checks, not a formal proof of the written comparisons.
