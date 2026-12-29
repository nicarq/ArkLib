# The actual raw projection on the weak lift

Use the unmodified experiment of [allseed.md](allseed.md), at a fixed returned root mask and any ordinary query, with the weak lift of [suffix.md](suffix.md). The statements are analytical bounds on the positive measures specified here. No assumptions on the 65 early multipliers, in particular independence from one another, are needed. Bring in the prior exclusions of tilt9.md and the through-A₁ and conditional late ranks as there. On the late-defect part use clipb.md separately when this is used inside allseed. Elsewhere, remove the whole late defect on the original path before exponentiation. Use the same earlier observations and prospective-mask domination as there, including the original L1 and L2 stopping charges. Let g be as in [linear4.md](../terminal/linear4.md), L and m as in [maskaverage.md](../terminal/maskaverage.md), P the packing, z₂ the true raw L2 response, and let

    w_r=L(1024⁻¹ Σ_k X₂[r,k]),   Q=Σ_r ‖w_r‖²,
    ℓ=Σ_{k<1024} gᵀ z₂[k]/256 = Σ_r ⟨w_r,c₂[r]⟩.

In particular these are the original entries even on rows 24 through 28. With V from tilt9.md and its associated weight exp(vx), 0≤v≤.000224, one has

    E 1_good exp(vx ± λℓ) ≤ exp(solo(λ)) η^1024 M(v)^8 (1+2^−38),

where M(v) is its independent one-product cost, η=2³²/q, q=2³²−99. Take v=0 to omit this last grid factor altogether. Example upper bounds for solo at λ=1,1.4,1.5,1.55,1.6,1.8,2 are .761, 1.527, 1.783, 1.924, 2.072, 2.787, 3.795. Run rawlinear.py alongside the universal checkers and the center.py, before.py and maskaverage.py checks in terminal. The projection calculation actually bounds the expectation of exp(t Q) with t=.2625 λ²/2 at the pre-L2 comparison by the same price. The fresh-mask inequality in l3/shape.md then gives the stated result. A separate joint calculation is required with the centered low and middle scores.

## Marginals and order

On the positive integral use the tilted comparison with all 45 late T₁ products, A₁ upper and the two full late B₁ products replaced, retaining V and the other data of [tilt9.md](tilt9.md). Compute the final suffix with the replacement values. Split all row means by convexity over their contributing subblocks with weights proportional to cell counts. The pieces from Z₁, O₁, early T₁, late T₁ and the final 832 cells of row 29 are handled below. The suffix is integrated first after conditioning on the two late B₁ reductions and the other readings except the fresh upper values. The fresh upper values are independent of those reductions, by the invertible low-to-reduced change of variables, and the final coefficients are forced zeros. Thus the compressed data are already fixed. Next integrate late raw products. Discard unneeded prior indicators, retaining only the Y₉,V tilt. The O₁ estimate is uniform at fixed earlier data, since the L1 opening point is independent of these raw products, of the L1 masks and of the setup after dropping later tests. No consistency or compression remains in this estimate. Pass to the T₀ grid for the response calculation only. Take Hölder weights .9 for Z₁, .1 for early T₁ if needed, using the tilt as a common measure. Neither contribution requires holding the other. The combined L1, L2 stopping factors and the T₀ grid cost have log <.059 by 1.000000002·1.01·η^(2²¹). The 45 raw products need no prior extension in this standalone version, since their individual block estimates include the corresponding densities. When applied inside a comparison that has already made one of these substitutions do not count its factor twice.

The Z₁ bounds below are uniform after fixing the first 640 big slots, D₀ and substituted B₀ as in [response.md](response.md), prior to T₀ and the prospective L1 masks. The arbitrary A₀ quotient may be correlated with T₀. It enters only the omitted columns treated below. The early T₁ bound uses just the unrestricted first 256 slots U. In both cases V is retained correctly. Indeed at arbitrary nonnegative weight J(U), the tilt9 prior Fourier estimate for exp(vx) gives the constant coefficient times E J plus error ≤2^−1300 (E J²)^(1/2). Apply Cauchy with J at the second-moment step there, also on the accidental zero-row event. In the only-row-22 case the q^−128 term still leaves over 1400 bits after the polynomial Fourier cost. When all rows vanish no comparison is needed. For the early T₁ weight below, even doubling the exponential slope costs less than 100 bits by the same marginal formula. The resulting residual easily fits the displayed rounding. Equivalently one can integrate Z₁ conditionally on the prefix before averaging the early block weight.

## Projection arithmetic

The signed cosine enclosure of angular() checks

    ‖L‖² ≤ d=.001446,     ‖L(M₀)‖² ≤ .072478661,   ‖g‖²≤B=.000001759,

where M₀=P(−1/2). The first quantity is 16 times the largest squared odd-root evaluation of g by the signed Fourier transform. Also ‖LP eᵢ‖²≤16 B wᵢ for wᵢ=1 at multiples of four and 2 elsewhere. For paired coordinates the two shifts differ by 64 and have real inner product zero. The trace and operator bounds of maskaverage.md apply.

For a block of 64 T₁ cells use grid(t) on its squared projected mean, exactly the estimate of maskaverage.md. There are 65/8 row units of early raw blocks and 45/8 of late ones. Jensen over equal blocks within a class multiplies t by that number. The first 65 products use only individual uniform or zero marginals at the unrestricted prefix. In particular identical or nearly identical early products cause no extra cost.

For the final 832 cells use [suffixcap.md](suffixcap.md). The 160 cells from A₁ and the two late B₁ uppers have independent grid letters except for the forced zero words, by complete.md. The remaining 104 nonbinary cells, 384 binary cells and padding are fixed as above. The squared norm of the projected mean is at most d·224·((104·8+384+160/2)/832)², by the infinity bound on each mean logical letter and PᵀP=diag(w). The checker rounds this up. The centered proxy norm is at most u=d(85/2)160/832² and trace ≤128u. For uniform field inputs use η^2560. The Gaussian bound in suffix(t) is t times the sum of trace and squared mean divided by 1−2tu, plus the density allowance. This final partial row carries weight 13/16.

For n openings, each of 32 cells, use opening(t,n) on their total weighted contribution. At each logical lane i take the mean of its 32 digits. Their words are the four components of a single extension value, as in earlytrace.md. Convexity over the n·128 lanes with weights wᵢ/(224n), after using the bound d on L, gives an exponent h times the square of this scalar mean, h=t d·224n/32. For a constant extension polynomial the scalar mean has magnitude at most 4/32. Otherwise use a variable with nonzero derivative polynomial. Off a set of probability ≤11/q⁴ in the remaining coordinates the extension is uniform. Charge η⁴ and the exact convolution of 32 independent uniform letters on [−8,7], with exp(64h) on the derivative exception. This uses no independence between different lanes or openings.

## Z₁ apart from the 12 columns touching the root quotient

Work on the T₀ grid conditionally on the earlier prefix data above. Use the notation of [center.md](../terminal/center.md). Delete columns c=129,…,140, and write p_r for the remaining fractions of the twelve rows, equal to one except p₆=7/16. When summing the included terms retain the mean divisor 1024 and scale each projected row by 1/√p_r. For the deleted terms retain the same divisor and scale by 1/√(9/16). By convexity the sum of these two squared norms majorizes the true projection score. Write U for the first vector, I₀ for the information in the final section of center.md, and m₀=E[U|I₀]. The conditional proxy for U−m₀ given there has trace ≤.17 and norm ≤.0081 after this scaling since the counts divided by p_r are ≤23. The target is to control the actual conditional mean too.

At a scalar z of z₁ let l,m',h be its digits (the quotient h is extended by the integer equality). For indicators A,B',H of the roles retained within a particular X₂ row use

    A l+B' m'+H h = (A−H/256)(l+.5)+(B'−H/16)(m'+.5)
                   −(A+B'−17H/256)/2 + H z/256.

We claim that at each fixed c and logical index i the average over its 16 cells of the absolute conditional means of the two centered digits is at most .0001 and .827 respectively. To verify this, consider a harmonic k=1,2,3, put x=πk/256 and γ=cos x cos(2x) cos(4x). Each occupied tap on a lower letter supplies modulus γ when the top is absent. For a word with the top present reverse the harmonic sign if needed so that the top has positive sign. Let W be the product of phases on the lower letters and let r=E[W 1_negative]/E W for the sign of the lower block. Build this ratio successively from the least significant low letter, starting at zero. Appending a new most significant letter with multiplier u=0,±1 gives

    r' = (Σ_{j=−4}^{−1} exp(2ixuj))/(Σ_{j=−4}^3 exp(2ixuj)) + r/(Σ_{j=−4}^3 exp(2ixuj)).

The first term differs from 1/2 by modulus at most tan(4x)/2 and the denominator in the second is 8 or 8γ exp(±ix). Since 4/7=1/2+(4/7)/8, iterating bounds |r−4/7| by e in average(). The top contributes its own four-value modulus cos x cos(2x) times |1+(exp(2ix)−1)r|. Bound the latter by √(1−48 sin²x/49)+2e sin x.

There are 44·31 taps. Every phase start among the eleven lower/top positions occurs four times. At most 32 slots meet a top, so at most 512 taps use tops. Averaged over 16 cell offsets at fixed i the count is 124, because only two offsets of sixteen use the top for each tap of a top-containing slot. Thus, writing ρ for the just-obtained upper factor per top tap, the average modulus is bounded by the chord of γ^(1364−n) ρ^n using n=0 and 512 with weight 1/4 on the latter. At all other harmonics use the 341-tap estimate of before.py. The low digit's nonzero Fourier magnitudes are 1/(2|sin(πk/256)|) at nonzero multiples of 16 only. For the middle digit they are 1/(32|sin(πk/256)|) off the multiples of 16. Summing these estimates proves the claim.

Therefore m₀ is the sum of a bounded error of squared norm ≤.319, a fixed mean of squared norm ≤.345 and a raw linear projection of the L1 masks. The first two bounds follow by summing separately row by row, as in average(). In the third term the multipliers are the mean X₁ over T₀. At each column the 44 raw rows have mean magnitude ≤1/2 including the top. The others have maximum four. Thus their weighted energy is ≤E=(66·16+44/4)·256·2048·7/4. The mask-to-raw map has trace square 128E and squared operator norm ≤64E as in earlytrace.md. The disjoint high-role averages followed by L P and division by 256 have squared operator norm at most d·23/(16·64²·256²) on weighted space. Hence the projected raw proxy has trace ≤.255 and norm ≤.255/2 using .2625 on the masks.

Apply Gaussian linearization first over the centered fluctuations with K=t/(1−2·.0081t). Use Young with fraction p on fixed mean plus raw, 1−p on bounded error. Integrate the raw linear projection by the same Gaussian argument. This gives part(t), namely

    K(.17+.319/(1−p)+.600/(p−.255K)),

for any .255K<p<1. No independence of the bounded error from the raw term is used.

## The omitted part

For c=129,…,140 all three roles are in row 6. Before scaling by 1/√(9/16), write this vector as the sum of D and R, the periodic plus constant part and the raw term of the same identity. The raw term at fixed X₁ again has a Gaussian proxy, now with trace ≤.01028 and norm ≤.01028/2. Use E≤110·12·2048·28 and 12 instead of 23. This uses the actual X₁ before the prospective masks. We need a separate periodic estimate uniform in the omitted A₀ quotient dependence.

The periodic function f=(255/256)(l+.5)+(15/16)(m'+.5) is multiplied at each site by LP eᵢ/1024. The constant vector norm is below .102. For each even moment through 64 apply Jensen over 128 orientations u. In each retained sum use just sites 16u,…,16u+15 in each of the twelve columns and multiply the variable coefficients by 128. There are 48 singleton and 144 paired sites, with norms bounded by √(16 B wᵢ)/8. This Jensen applies before any projection of absolute values.

For products of powers of f at these sites, expand over residues modulo 256. At fixed setup average all independent L1 masks. On each Fourier term discard all row characteristic magnitudes except b=66,…,108. By Cauchy and an independent replica the remaining bound is the square root of the expectation of their squared product. This eliminates the A₀ dependence before integrating the T₀ digits. In particular the replica coefficient on each tap is a difference of independent signed masks.

The digit positions used by different sites are all distinct. The fixed residue modulo 16 distinguishes the sites within a column, while the column and tap distinguish the addresses otherwise. Even when digits share an underlying word, [earlytrace.md](earlytrace.md) gives the product of exp(−.00149 min(120,dist(hb,256ℤ)²)) over all positions of ordinal below eight, where h is the site harmonic and b the replica coefficient. This follows by the same chord on the total capped cost of the at most eight lower letters in one word. Apply Hölder exponent 64 on the replica masks for each nonconstant site, filling missing factors by one. At most D₀=1536 candidate positions per site are not counted among M=43 rows. Put x(h)=exp(−64·.00149 min(120,dist(h,256ℤ)²)). For h=1,2 bound the sign average by v per occupied tap, v=max(x(h),√((1+x(2h))/2)). Averaging over supports gives attenuation

    [v^(31M) (1+.246(1/v−1))^D₀]^(1/64)

by l3/shape.md. The two independent masks' exponents cancel the square root. For h≥3 use fugacity z=1/4 on both masks and bound the 128th power by

    (1+4zx(h)+2z²(1+x(2h)))^(128M−D₀) (1+2z)^(2D₀) / (2^129 z^31)^(2M).

The checker gives attenuations .281,.029,.0004, then .000005 for all remaining harmonics through 128, including the alias. For a singleton occurrence of f its weighted Fourier ℓ₁ cost is ≤1.52 by the middle-digit formula at the first three harmonics and Parseval 16√43 for the rest. For multiplicity j≥2 use 1.63 times the mean of |l+m'+1|^j under independent uniform digits. Indeed every coefficient is bounded by the absolute moment of f, which decreases under the individual contractions by convexity and symmetry. The sum of the attenuation weights is below 1.63.

Expand ‖D‖^k at an even k using k/2 inner products. Each coefficient is bounded by the product of the just-given vector norms. Thus an upper bound is k! times the coefficient of degree k in

    exp(.102 X) ∏_{w=1,2} (Σ_{j=0}^{64} a_j (X √(16 B w)/8)^j/j!)^n_w,

where a₀=1, a₁=1.52, the remaining a_j are the preceding scalar bounds and n₁=48,n₂=144. In omitted() the convolution rounds positive coefficients upwards. On the original full sum before Jensen, ‖D‖≤1.74 by √(224d)·16·12/64. Truncate the exponential through degree 31 in the square, bounding the remainder by exp(t·1.74²) ‖D‖^64/1.74^64. This yields polynomial(t).

Finally split included and omitted components by Hölder with weights 1−f₀ and f₀. Put y=t/((9/16) f₀). Use Young on the two vectors D,R with weights g₀ and 1−g₀, then Hölder again with the same weights. The omitted log price before multiplying by f₀ is

    g₀ log polynomial(y/g₀²) + (1−g₀) y·.01028/((1−g₀)²−y·.01028).

The checker rounds the polynomial argument upwards and minimizes over valid fractions. Combining this with (1−f₀) part(t/(1−f₀)) proves zprice(t). The omitted calculation is entirely marginal relative to the included calculation. It never fixes omitted quotient digits while asserting an independent law for the same source.
