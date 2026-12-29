# L5 exhaustion without a test on the L5 columns

Fix the request and query before sampling in [the original experiment](../Challenge.lean). Write F₂, B₂, V₂, F₃, B₃, V₃ for full successive ranks in [the opening comparison](../terminal/combine.md). Each B includes its opening partner D. Require full T₄ rank on the remaining setup directions, and actual one-attempt admission at least 1/40 at L3 and L4. Then

    Pr[these conditions, reach L5, E₅ ≤ 47,009,140, exhaust L5] < exp(−94).

Here E₅ is the physical squared norm of the source. [The L5 energy estimate](../terminal/finish4.md) charges the excess over that cutoff at less than exp(−96) on the same ranks. Thus the [earlier test](range.md) on 560 cells can be removed from this bound. All the prices below apply to intersections in the original experiment. No one of them bounds the probability that the rank or admission conditions themselves fail.

This is a written proof with arithmetic certificates. From the enclosing original directory use a new output path with

    python3 -I -B replay.py /tmp/akita-joint --jobs 6 --section joint --section openings --section masks --section fourth --section terminal

The joint section rebuilds all tables it uses. It runs odd.py, the separate layout and class checks in layout.py, and integrate.py.

## Which randomness is available

Keep the original shared setup observation tree of [range.md](range.md). In particular choose the first passing attempt at each level. X₄ is already known when deciding L4. The fresh point for the eight L4 openings can be exposed earlier since neither reaching X₄ nor the decision to pass L4 uses it. On the leaf before reading T₃ the point fixes the first four opening rows and hence twelve low cells used below. Rows 4 through 7 of this opening depend on the actual T₃ or compression bits.

On an L4 pass the X₅ source concatenates the following 128-word cells. Use zero-based indexing.

| Indices | Source |
|---|---|
| 0…511 | Alternating low and high balanced radix-64 response digits |
| 512…559 | Eight opening outputs in six planes |
| 560…895 | 56 image outputs T₄ in six planes |

Columns with residue j modulo 128 contribute to the same L5 response column. At j=2k or 2k+1 the four response inputs are from L4 columns k+64i for 0≤i<4. For each even j there are two T₄ low cells if k<24 and three otherwise. Every odd j contains exactly one top plane of energy at most 896, one or two T₄ low cells, and in the former case one low opening cell. These counts follow by listing 565+6i modulo 128 and 5+6i below 48. Use the packing identity of [StockSource.lean](../StockSource.lean). The logical energy weights are 1 on indices divisible by four and 2 elsewhere.

On its full-rank leaf T₄ is uniform over the field. Dominate it by the centered 32-bit grid at density η^(56·128), η=2³²/(2³²−99). Bound the top digits deterministically before using independence of the remaining five planes of each word. All L5 range majorants below then use **disjoint random digits for distinct columns** at fixed earlier data.

To pass from the actual L4 selection to a prospective draw, use the geometric sum bounded by 40 on the admission event. Given enough accepted candidates, its rows are independent uniform accepted masks, by conditioning on the acceptance indicators as in [aggregate.md](../terminal/aggregate.md). Pool failure contributes zero to this event. Keep the L4 pass condition until all uses of the actual digit ranges or cap have been made. After bounding T₄, reverse the observation order V₃, B₃, F₃ at density at most η^(102·128) as in [earlier.md](../terminal/earlier.md). This gives independent uniform T₃ words and independent suffix bits on the comparison grid. No extra setup or intermediate test is part of the protocol.

## A sharper range price

Let μ be the full signed weight-31 shell in dimension 128, ν the inner shell of [uniform.md](../uniform/uniform.md) and α=.7115. Then μ−αν is positive of mass 1−α. Both laws are centrally symmetric and have covariance (31/128)I. For a fixed physical cell with entries bounded by 64 in absolute value and energy e, let X be any output coordinate of the negacyclic product with a random mask. Jensen applied to cosh(t√u) under the normalized difference gives

    α Eν exp(tX) ≤ Eμ exp(tX) − (1−α) cosh(t√(31e/128)).

We upper bound the first term using the exact number of occupied sites. Write f(x)=cosh(t√x). The expectation is the elementary symmetric mean of order 31 of the 128 values f(xᵢ), with xᵢ the entry squares. At fixed sum it increases when mass is moved from a smaller x to a larger one, within [0,4096], provided 64t≤1.4. Indeed with all other entries fixed the variable part is proportional to

    f(x)+f(y)+h f(x)f(y),   0≤h≤30/97.

Here h is the ratio of the symmetric sums of orders 29 and 30 on the other 126 sites. Count extensions of each 29-subset and use f≥1. The derivative f′/(1+hf) is increasing since at z=t√x

    z cosh z − sinh z ≥ z³/3 ≥ h (sinh z cosh z − z).

The last parenthesis divided by z³ increases on this interval by its positive series. Its endpoint ratio is below one by shell.py. This proves the transfer by differentiating along x+y constant, including zero by continuity.

Thus fill as many sites to 4096 as possible and use at most one other positive entry. Interpolate that entry by the chord of f. For g full sites the endpoint bound is

    Σᵢ binom(g,i) binom(128−g,31−i) cosh(64t)^i / binom(128,31).

Call the interpolated bound minus the Jensen term Dₜ(e). On intervals of width 32, shell.py uses the upper endpoint for the first term and the lower endpoint for the subtraction. With ρ=1−loss/10⁶ and t=−log ρ use the exact cosh endpoint, rounded upward, and the first ten nonnegative terms of cosh at the lower bound (1−ρ)+(1−ρ)²/2 for t. For slope s take the maximum of this interval bound times exp(−s e_left), giving a certified H with Dₜ(e)≤H exp(se). The function known uses the maximum over the entire allowed range.

## Smoothing with the remaining T₄ cells

Fix any of the certified tilts. In a column with l T₄ low cells transfer only those l masks to the full shell at cost α^−l, on the nonnegative overflow indicator. Use the periodic geometric majorant of [range5.md](../uniform/range5.md), with M=1024, endpoints 2016 and 2081, θᵥ=2πv/M. Bound the modulus for each remaining inner mask by its real exponential moment. Thus an upper price for the column on the inner law, including all rotations, is

    ∏known Dₜ(e) · Σᵥ wᵥ ∏low Fᵥ,
    wᵥ=128(ρ^2016+ρ^2081)/(M α^7 |1−ρ exp(−iθᵥ)|),
    Fᵥ=(Σᵢ |cosh((t+iθᵥ)aᵢ)|/128)^31.

Here low means just the T₄ low cells and aᵢ are physical entries. The elementary symmetric mean inequality on the full shell gives Fᵥ. The seven factors of α include the normalization in the known cells. No independence of signs after conditioning is used.

Take Lⱼ to be the minimum of the valid majorants for that column, with top digits already bounded uniformly. This permits a different tilt and exponential envelope at each moment order. Call the Lʳ norm upper bound for the sum over v on the independent T₄ grid C(r,l,t). It is computed by shell.columns, using the same cell tangent and Minkowski argument as [range.md](range.md), without deletions. At order r and slope s on the **r-th power**, if every known cell uses H for slope s/r, the conditional moment is bounded by

    E_T₄ Lⱼʳ ≤ C(r,l,t)^r H^((7−l)r) exp(s Σknown e).

The odd columns below replace some H factors by direct ceilings. The even columns use the exact choices in gridcost.py.

## Odd columns

On an L4 pass the raw response norm squared is at most S=776026197. For any n odd columns let J be the 4n raw columns that feed them. If the complement has raw energy at least m, the sum of the 4n packed high-digit energies is at most

    (√((S−m)/2048)+√(224n))².

Indeed the high digit differs from the raw value divided by 64 by at most 1/2. Use the triangle inequality with the packing weights. For n=64 and m=0 this gives a total below 541000.

For n=1 and 2 we may use m=220000000 and 210000000 respectively except on a joint event of probability below exp(−96). To see this, take the cyclic donor order and high-digit comparison of [l5.md](../terminal/l5.md) with no opening reservation. There are 573 low T₃ cells and at most 12n are lost to J. Every other response column has form Aε+b, where the independent fair signs represent the centered digits of the available donors via coefficients 1/2,1,2,4,8. The translation b can depend on previously exposed columns. For a column with k donors write G=AᵀA and set

    trace G=T=k·(341/4)·31·224,
    ‖G‖≤Λ=(341/4)·3·2·170,    max diag G ≤ d=4·31·64.

The trace uses PPᵀ diagonal of trace 224 and every mask column of squared length 31. The norm uses the original accepted filter and ‖P‖²≤2. A physical pair gives a sum or difference of two mask columns, so the diagonal bound follows by triangle inequality.

For u=2·10⁻⁶ remove the fixed diagonal from the sign quadratic. Then replace signs by standard normals successively, using cosh x≤exp(x²/2) on each remaining linear occurrence. Writing B=G−diag G, all eigenvalues are at least −d. The Gaussian integral gives

    log E exp(−u‖Aε+b‖²) ≤ −uT + u² TΛ/(1−2ud).

Indeed the linear term costs at most 2u²Λ‖b‖²/(1−2ud), canceled by −u‖b‖². For the determinant apply −log(1+x)≤−x+x²/(2(1−2ud)) for x≥−2ud to each eigenvalue of 2uB. Use trace B=0 and trace B²≤trace G²≤TΛ. Multiply backwards over the columns, using one on J. odd.py checks the lower tails including binom(64,n), the density for first passage, T₃ and the high-lift envelope. This exception is paid on the original event before charging any T₄ cost.

The resulting bounds are 290000 per bundle and 300000 for any two. Use the four tiers 50000,100000,150000,290000 on the four response energies in each odd column. Their respective counts are at most 64,10,5,1 by the total and pair bounds. With the top at 896 and any remaining opening at 229376, odd.py checks the individual L⁶⁰ prices (9,90,575,22000)·10⁻⁸. By Minkowski the sum on odd columns has norm below .00027, uniformly at the fixed earlier leaf.

## Even columns and the mask test

Each response term now uses the squared low balanced radix-64 digit. A single L4 column, after freezing the available translations, has m∈{1,2,3} donors of independent uniform digits on [−16,15], packed and multiplied by the actual L4 masks. Let U be its weighted sum of 128 squared low digits. The next bounds on E exp(sU) are uniform in that translation. Put

    Φ(s)=mean exp(sx²) on x=−32,…,31,      M(s)=Φ(s)^32 Φ(2s)^96.

For the scalar DFT with normalization 1/64 let q_s(j) be the absolute coefficient of exp(sx²)/Φ(s). The sign before taking the absolute value is (−1)^j. Indeed the Fourier coefficients of x² shifted by 32 are nonnegative by the cyclic second difference in [aggregate.md](../terminal/aggregate.md), and pointwise powers give convolution. For nonzero j the series starts at degree ≥1. Since Φ′(s)/Φ(s)≤1024, q_s(j) is nondecreasing through s=1/1024. The constant coefficient is one for all s.

Form the folded vector f_s(j)=q_s(j)+q_s(j+32) on ℤ/32. For y in (ℤ/32)^128 put F_s(y)=∏ᵢ f_{wᵢs}(yᵢ), with wᵢ the logical energy weights. Write ψ(j) for the modulus of the digit characteristic, which is one at multiples of 64, zero at all other even j and 1/(32|sin(πj/64)|) for odd j. For a vector z modulo 32 form Ψ(z) as a product over the physical groups of the packing map.

* A singleton uses max over the two lifts of ψ(zᵢ).
* A pair uses the maximum over h=0,32 of ψ(zᵢ+zⱼ+h) ψ(zᵢ−zⱼ+h). Changing either lift by 32 shifts both arguments by 32 modulo 64.

Even singleton sites must vanish modulo 32. For equal parities a pair must vanish modulo 32 in both coordinates, by adding and subtracting the two congruences. In particular a pair of odds never survives. Thus apart from the all-zero choice the only groups to tabulate are odd singletons and mixed pairs, in either orientation. Write a and b for the lists of values on the odd singleton and one orientation of the mixed pair.

Each mask has odd weight, so its matrix C is invertible modulo 2 and modulo 32. Expanding the moment by characters, discarding the translation phase and grouping lifts gives

    E exp(sU) / M(s) ≤ Σ_y F_s(y) ∏ᵢ Ψ(Cᵢᵀy)
                     ≤ ∏ᵢ H_m(Cᵢ,s)^(1/m),
    H_m(C,s) = Σ_y F_s(y) Ψ(Cᵀy)^m.

The last step is Hölder with common weight F_s. Two bounds are used.

**For every mask.** With p>1 and p′ its conjugate exponent, Hölder and the permutation Cᵀ give

    H_m ≤ ‖f_s‖ₚ^32 ‖f_{2s}‖ₚ^96
           [(1+Σ a^{mp′})^32 (1+2Σ b^{mp′})^48]^(1/p′).

Here and below all vector norms use counting measure. zprice.transform uses p in sixteenths and verifies the rational powers by integer roots.

**A rare class of masks.** At s₀=.000200 test whether the contribution to H₂ from y nonzero modulo 2 is greater than 1/2. For each fixed accepted mask that passes this upper bound and all s≤s₀, m≥2, we have H_m≤exp(.5). Indeed for binary zero the only possible y is zero modulo 32. Its contribution is f_s(0)^32 f_{2s}(0)^96. Apply monotonicity to all factors and Ψ≤1. A mask above the test threshold is called bad below. The test concerns the analysis alone.

Here is the expectation proof that a prospective accepted row is bad with probability <exp(−15). At s₀ use p=4/3, p′=4. Fix a nonzero parity pattern u=y mod 2 and w=Cᵀu. The maps of the lifts are bijections between these parity classes. Apply Hölder on this class. Denote the norms of the even and odd subvectors of f_s by j,k and of f_{2s} by l,m′, all at exponent 4/3. The first factor is the product X(u) of the corresponding choices for the 128 coordinates. For the second factor define x=(Σ a⁸)^(1/4), y′=(Σ b⁸)^(1/4). It is the product Y(w) of 1 on zero groups, x on odd singletons, y′ on mixed pairs and 0 on pairs of odds. Both x and y′ are below one.

Use N(d,i) for the number of weight-i binary vectors of cyclic rank d and B_d for the maximum-fiber bound of [aggregate.md](../terminal/aggregate.md). The rank of w is d if that of u is d. For fixed u of rank d and each w the probability is at most B_d/(α binom(128,31)) since the actual accepted set contains the inner shell. On this rank the sums of X and Y are respectively at most

    A_d=min((j+k)^32 (l+m′)^96, j^32 l^96 Σᵢ N(d,i) max(k/j,m′/l)^i),
    V_d=min((1+x)^32 (1+2y′)^48, Σᵢ N(d,i) max(x,y′)^i).

The second estimate uses at most one odd position per surviving pair. Therefore the expected nonzero-parity sum is bounded by

    Σ_{d=1}^{128} A_d min(1, B_d V_d/(α binom(128,31))) < exp(−15.8).

This is zprice.grade. For the rank term compute with the rounded upper norms throughout, including the prefactor and the denominators of the ratios, so the combined products still dominate. Markov gives the claim. The three prospective rows 4 through 6 are independent given a full pool. Use four classes i=0,1,2,3 according to the exact number of bad rows. Each costs at most binom(3,i) exp(−15i). For m≥2 and s≤s₀ use the universal price for min(m,i) rows and the lesser of that price and exp(.5) for the rest. When i=3 every row receives the universal price. For all other m,s use the universal price throughout. The class is assigned before the first-success charge.

Finally take the minimum with the second-moment and upper-lift bound of [aggregate.md](../terminal/aggregate.md#bounding-the-large-values-of-z) for the **full** moment, using the uniform second moment bounds (74,46,41)·10⁶. This estimate applies directly to the translated cell, without identifying a signed moment with the absolute Fourier sum. The script tries positive cutoffs a with β>s in that formula. Interpolate between grid points by log convexity of the actual moment. Call the resulting bound Z(m,i,s).

## Joint treatment of the opening and response

The three point classes are the ordinary case with no Boolean axes, a single Boolean axis apart from the fallback, and ρ₇=0 as the sole Boolean axis. For each we take three Hölder branches as in [earlier.md](../terminal/earlier.md). In a given branch r, freeze complete groups of row r for the comparison of its opening. In each triple (a,b,c), reserve cells [a,b) in the row and take the cyclic response order c,…,255,0,…,c−1. Freeze the entire interval [a,c) of this row for the response donors.

| Branch | Ordinary | One Boolean except fallback | Fallback |
|---|---|---|---|
| 4 | 84,140,140 | 133,238,244 | 98,126,244 |
| 5 | 157,213,213 | 129,241,241 | 101,122,241 |
| 6 | 181,237,238 | 132,244,244 | 97,125,244 |

For the ordinary order also freeze in each row the low digits from the cut up to the next high digit if that high's group crosses the cut. For the other two use the freezes in [l5.md](../terminal/l5.md). faces.pattern checks every crossing, the independent upper lift price, and that at least one donor remains at every column. The combined comparison factor for selection, both setup grids and the worst lift envelope is below 45.

Fix the point. Write the joint exponential to be estimated as a response factor times the opening factors for rows 4…7. Keep the first twelve cells at any known common ceiling. In each branch retain the response factor unchanged, and take the cube of just its own row's opening factor. Keep row 7 common. Take the geometric mean by Hölder. In the branch integrate the late columns [a,c) first, with the reserved cells fixed. The remaining donors in these columns do not enter the reserved row. After the lift comparison the other columns never use a late donor or a reserved cell. The opening can now be integrated over the reserved groups, uniformly over the earlier translations. Finish the other response columns by backwards integration. The binary row 7 can be averaged last. Thus no step treats the openings as independent of all the responses.

For one opening use the per-lane chi-square score D of [opening.md](../terminal/opening.md). The one-Boolean layouts and the binary row use four.py. For each ordinary reservation in rows 4 through 6 mark the first five positions of each complete group, using the same top-digit argument as earlier.md. Use all eight axes, with the order checked by faces.py and the shorter Taylor remainder of [profile.md](../terminal/profile.md) in profile.tight. The mean of D is below 2⁻¹⁷⁰ on ordinary points, below 2⁻³⁸ for any single Boolean choice. Charge two or more Boolean axes and the union of D>2⁻²⁰ on the four rows at cost below 2⁻¹³⁹ in the original law. These are tests of the fresh point alone.

For a row with simultaneous tilts uᵢ on its three even planes, a pair of logical lanes gives eight physical words of common weight w. Under uniform field words, dominate their joint exponential moment by η⁸ ∏ᵢ Φ(wuᵢ)^8. For the second moment double all tilts. Cauchy using chi-square ≤3D for the pair therefore increases this upper bound by a factor at most

    1+δ ∏ᵢ r(uᵢ),    δ=7/4096 ≥ √(3·2⁻²⁰),
    r(u)=max_{w=1,2} (η Φ(2wu)/Φ(wu)²)^4.

In fact the η in r only enlarges the estimate. By Hölder for a sum of two terms, bound the factor by ∏ᵢ (1+δ r(uᵢ)³)^(1/3), setting an absent plane's tilt to zero. There are sixteen pairs independent within the row at this fixed point and translation. For an opening plane of tilt s the resulting charge is

    [M(ns) (1+δ r(ns)³)^(16/3)]^(1/n),

with n=3 for rows 4…6 and n=1 for row 7, besides the field density for the opening words. In monomials with some zero powers, pay the corresponding factors at tilt zero outside the moment expansion. Even if all twelve are charged the multiplier is at most (1+δ η¹²)^32. The final check in faces.py includes this factor and the four output densities η¹²⁸, together with all earlier densities and the price of 40, within 45.


## Summing the moment bounds and charging exhaustion

Let L be the sum of the column range bounds and p=.02812. When the L5 source energy is at most 47009140, the filtered energy and pool comparisons in [uniform.md](../uniform/uniform.md) and [positive.md](../quadratic/positive.md) give actual admission at least .9927(p−L). For any 0<b≤114 the conditional exhaustion probability is at most

    min(1, exp(b(L/p−1))) ≤ exp(−b) ∏ⱼ exp(b min(Lⱼ/p,1)).

Use one factor for the entire odd sum. The inequality holds because if any summand exceeds p its factor alone cancels exp(−b). For v≥0 an upper bound on each factor is

    P_b(v) = Σ_{0≤r<60} (bv)^r/r! + exp(b) v^60.

Below one pull v^60 out of the series remainder. Above one the last term suffices. The independent T₄ low grids allow multiplication before integrating T₃. For the odd factor use the uniform norm .00027 to obtain exp(b·.00027/p)+exp(b)(.00027/p)^60. The remaining calculation therefore needs only the 64 even factors. After paying the odd exception, it uses no high response digits and can drop the L4 pass requirement, keeping the prospective low digits defined on all candidates.

Fix the mask class and a ceiling x on the first twelve opening cells. For a monomial of the even factors take an order r from the table for each k. In the three opening branches the four response cells of column k are each charged once per branch and those twelve log bounds are averaged. More precisely, if hₘ of the twelve have m donors, the factor for a positive power of column k is at most

    C(r,l,t)^r H^((7−l)r) p^(−r)
    · ∏ₘ Z(m,i,s)^(hₘ/3) · O(k,s).

Here i is the mask class. Use exp(sx) for O at k<12, the opening charge above with n=3 at 12≤k<21, the same with n=1 at 21≤k<24 and one at k≥24. For order zero use one, with the uniform overhead already charged. This is a product bound for the **joint monomial integral**. The branch comparison remains uniform in the other translations and in the unobserved earlier openings under the fixed ceiling. The comparison factors outside the product only occur once. Choose the least bound per power in the finite list. For intermediate orders use log interpolation. Indeed a mixed order vector is a convex combination of vectors of neighboring orders and Hölder applies to the joint nonnegative integral, including its event indicators. The constant multiplier is unchanged. The result factors even for unequal choices of neighboring orders. Sum with the nonnegative coefficients of P_b by distributivity. There is no independence assertion about the actual response columns.

On the ordinary point class take x=90000,91000,…,210000 as ceilings on X, the maximum of the first twelve opening energies. Choose the best b for each ceiling and mask class. This choice uses only data available before the T₃ and T₄ comparisons, together with the prospective masks for L4. At every x the resulting upper function is nondecreasing, checked in integrate.integral. For its values v₀,…,v₁₂₀ the integral on X≤210000 is at most

    v₀ + Σ_{j=0}^{119} (v_{j+1}−vⱼ) Pr[X≥90000+1000j].

Use the union bound over the twelve [single-cell estimates](../terminal/cells.md) with the common discard paid separately. The stock price for X>210000 is bounded once by the same tail at 209999, before any L4 selection price. For one Boolean axis use the ceiling 210000 and total point mass ≤16/(2³²−99)⁴. No marginal tail bound is multiplied by the mass of a point class with which it may be correlated.

The pre-T₃ data, including the rank and admission hypotheses needed by the first twelve opening estimates, may be retained during their integration. The L4 masks are sampled independently of these data in the comparison integral. For clarity, start from the actual selected contribution with the original setup fixed. Retain the selected mask class in the geometric bound. The single prospective attempt is then integrated against its own accepted law. For each fixed such proposal the chosen bound holds after the comparisons, with its only remaining dependence on earlier randomness through X and the point class. It is at this stage that the probability bound for the prospective class multiplies the earlier integral. This procedure never conditions the setup on eventual passage.

## Reproduction and budget

All comparisons use rational or integer bounds. zprice.py computes the absolute scalar Fourier coefficients by the cosine intervals of l5.py and a positive Taylor enclosure. Its powers are rounded up using integer roots and checked by integer inequalities. Exponent choices in transform do not have to be optimal. In gridcost.py the tangent choices and the log guesses are verified by the one-sided exponential bounds from terminal.py and aggregate.py. In integrate.py prices are in millionths of a natural logarithm, rounded upwards. Positive and negative exponentials use upper powers and reciprocals of lower powers respectively. The checker uses full-precision integers for the final polynomial products. The following log values are rounded diagnostics.

| Component | Log of upper bound |
|---|---:|
| Ordinary points after selection and densities | −97.78 |
| One Boolean axis after selection and densities | −100.00 |
| All other charged events | −95.25 |
| Total | −95.17 |

The third row includes exp(−104) from cells.md, exp(−96) for the odd-column energy comparison, 2⁻¹³⁹ for the additional endpoint exclusion and the maximum-cell tail at 209999. The total is checked strictly below exp(−94). L5 source energy above its cutoff is a separate event as stated at the start.
