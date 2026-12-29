# Conditional fourth moments and the six diagonal blocks

Use martcov.md with its eleven fresh donor cells at a position k and unrestricted final quotient. The bounds below hold conditionally at fixed translations and masks, without any independence across output coordinates. The added mask hypotheses in this note are **unpriced**. See the last section for how the estimate fits the original selected law, separately from the probability of these hypotheses. Run python3 -B jointquad.py alongside the terminal files.

## Tests and conclusions

Put G=.993612. Write B for the concatenated donor maps CᵣP before high division, and nᵢ,gᵢⱼ for the diagonal and other entries of BBᵀ as in high4.md. Retain the earlier occupancy and overlap hypotheses. Impose three more conditions on these 11 sparse masks.

* For any four distinct sites, each site's rotated supports, across the donors before packing, have at least 70 taps not in any of the other three rotated supports. The same follows for fewer sites by padding.
* At each i, nᵢ minus the sum of the three largest absolute gᵢⱼ with j≠i is at least 120.
* For p=1,2,3 let Cᵖᵢⱼ=(G^(nᵢ+nⱼ+2p gᵢⱼ)+G^(nᵢ+nⱼ−2p gᵢⱼ))/2 for i≠j, and zero on the diagonal. For both patterns w=(1,2±√2,2,2∓√2) repeated to length 128, require (1/2)∑ᵢ wᵢ∑ⱼ Cᵖᵢⱼ≤Pₚ, where (P₁,P₂,P₃)=(12,15,20).

Write L=l+1/2 and U=m+1/2 for the low and middle logical digits. For any unit real direction of a packed evaluation on an odd root write r for its logical coefficient vector. It has ∑rᵢ²=112, ∑|rᵢ|≤114 and |rᵢ|≤2 by fixed.md and projection.md. For every such r,s we have

    E(r·U)⁴ < 26,250,000,       E[(r·L)²(s·U)²] < 9,200,000.
    E|Û_f|⁴ < 70,000,000,      E[|L̂_f|² |Û_f|²] < 36,800,000.

The complex evaluations are unnormalized and after packing. For the first complex bound average the real fourth moment over angle, getting factor 3/8. For the mixed bound sum the four choices of real and imaginary parts.

The tests bound ∑ᵢⱼ |rᵢ sⱼ| Cᵖᵢⱼ by Pₚ by arithmetic-geometric mean. Indeed the absolute row sums of Cᵖ repeat after 64, since the singleton pattern repeats and a simultaneous rotation by 64 changes the signs of the g entries at most. Also rᵢ²+rᵢ₊₆₄²=wᵢ for one of the two patterns by the quarter turn of the evaluation, and similarly for s.

## Letter damping for four-site tests

Use the actual digit series on residues modulo 256 after translation by 136. Then L(j)=(j mod 16)−7.5 and U(j)=floor(j/16)−7.5. The checker groups the absolute discrete Fourier coefficients of a product Uⁿ Lˡ at the same site by h=distance to 128ℤ. At h>0 denote this sum by a_{nl}(h). The magnitude for each sign is half the total, treating h=64 by an independent dummy sign. Write K=21.25. At h=0 the constant is the ordinary grid moment of the two independent centered digits, and the frequency 128 coefficient has magnitude one half times the Uⁿ mean if l=1, zero for l=0 or 2. Only l≤2 occurs in these series. At l=0 all nonzero multiples of 16 have zero coefficient. The script uses rational enclosures of the trigonometric values from ../l3/certificate.py.

For one uniform centered input digit, the characteristic magnitude at frequency k has the bound G^(k²) for |k|₂₅₆≤18 and G^216 for larger residues, checked by the finite sine quotient. It vanishes at 128. The packing argument of ../l3/earlier.md therefore permits unweighted cost min(|v|₁₂₈²,54) on each unpacked tap value v, doubled on nonsingletons. Indeed for a pair a,b, a large residue of a+b or a−b pays 216, or both are small and half-sums and differences recover representatives modulo 128 with the required square-sum identity. This remains valid when some frequencies are 128. The disjoint-support test therefore gives a damping factor at most G^(70∑min(h²,54)) on up to four sites, with no contribution required from any other tap.

If the positive residue magnitudes instead sum to at most 9, no saturation is needed. Each unpacked sum of signed small representatives has absolute value ≤9 and each packed sum ≤18. Actual lifts to frequencies modulo 256 can at most change the packed entries by 128. Such a change can only increase the absolute residue. With signs εᵢ at the active sites the cost is at least

    ∑ nᵢ hᵢ²+2∑_{i<j} εᵢεⱼ gᵢⱼ hᵢ hⱼ
    ≥ ∑ nᵢ + 2∑_{i<j} εᵢεⱼ gᵢⱼ + 120∑(hᵢ²−1).

This uses 2(hᵢhⱼ−1)≤(hᵢ²−1)+(hⱼ²−1) and the three-largest test. Frequencies 128 are absent from this lower bound. The argument is for absolute values of the true characteristic functions. The independent signs here describe enumeration of Fourier coefficients, not independent signs of the conditioned masks.

## Summing the tests

For a product type a=(n,l), define

    A(a)=∑_{h=1}^9 a_{nl}(h) G^(120(h²−1)),
    O(a)=∑_{h=1}^{64} a_{nl}(h) G^(464 min(h²,54)).

O uses the stronger one-site cost from nᵢ≥464. Define T(a₁,…,aₖ) as the sum of the products of the amplitudes for h>0 with total at least 10, times G^(70∑ min(h²,54)). The checker uses convolution with a final overflow slot. For two distinct sites, one direction coefficient per site and both residues positive, the combined absolute bound is

    Q(a,b)=A(a)A(b)P₁+114² T(a,b).

The small frequencies give precisely the sign average C¹ after the A factors. Extra coefficient powers at each site cost at most two each.

For three distinct sites with one direction coefficient per site, after the A factors the sign-and-site sum for small frequencies is ≤P₂^(3/2). In detail, take product measure on site and Fourier sign with mass |rᵢ|/2 on (i,ε). Put on each of the three edges the factor G^((nᵢ+nⱼ)/2+2εᵢεⱼgᵢⱼ) times the indicator i≠j. Its L² norm is at most √P₂. The integral of the product over the triangle is bounded by the product of those three norms by Cauchy twice. On four sites use the three perfect matchings and Hölder with exponent three, putting (nᵢ+nⱼ)/3 instead of (nᵢ+nⱼ)/2 on each edge. In each cubed matching, after dropping distinctness across edges, the two edge integrals are each ≤P₃. This gives P₃².

For the middle fourth moment abbreviate (a,0) by a. The five multiplicity patterns 4, 31, 22, 211 and 1111 have respective bounds

    (808.5625+O(4))·4·112,
    4·4 Q(3,1),
    3[112²(K²+2K O(2))+4 Q(2,2)],
    6[112 K Q(1,1)+2 A(2) A(1)² P₂^(3/2)+112·114² T(2,1,1)],
    A(1)^4 P₃²+114⁴ T(1,1,1,1).

These use ordered sums over the distinct sites. For example the repeated site in 211 supplies its constant K with squared-coefficient sum 112, or an additional coefficient factor at most two in the triangle estimate. In 22 one or both squared digits may contribute a constant. All one-site fourth moments are bounded by the grid fourth moment plus the one-site error.

## Mixed fourth moment

Use a two-digit subscript nl for type (n,l) below. At a site occupied only by L or L² every nonzero frequency except 128 is a nonzero multiple of 16 modulo 128. Terms containing any such frequency together cost at most

    err=114⁴ · 15² · 79 · 28 · G^(54·70).

Indeed one such site already pays the entire damping. The letter Fourier norms of L and U are below 15 and 28. Multiplying letters at one site does not increase the product bound by convolution, and 28²≤79·28. This estimate includes all index coincidences in its coefficient sum. Retain only 128 at a lone L and only the constant at a lone L². Products with U at the same site use their full joint spectra above.

One more fact used for two parity terms is that E of the product of the two frequency-128 characters at distinct sites i,j vanishes unless i−j is a multiple of 32. For any one donor the parity transform is PᵀCᵀ(eᵢ+eⱼ). A vector killed by Pᵀ over the binary field must vanish on the singletons and be constant on each pair, so its polynomial is divisible by 1+X³². Invertibility of Cᵀ over the binary negacyclic ring preserves this divisibility, as in column4.md. Thus a nonmultiple difference forces an odd coefficient and the asserted zero. In particular ∑ |rᵢrⱼ| over surviving distinct pairs is ≤3·112 by Cauchy.

Let i,j be the two L sites and k,l the two U sites. Besides err, use the following upper bounds with M=Q(10,10), D=O(20).

* For i=j disjoint from both U sites use 112 K [112(K+D)+M].
* For i≠j disjoint from both U sites use [114²(112D+M)+3·112² K]/4. The two L characters each cost an amplitude 1/2. If k=l and the U² contribution is constant, use the parity fact.
* For i=j touching one or both U sites use 8 Q(12,10)+448(K²+O(22)). In the first term either U site may coincide, and the two extra coefficients at the merged site cost at most four. In the second term use ∑rᵢ²sᵢ²≤448.
* For i≠j and exactly one of those two sites touched, use 4·114 Q(11,10)+2·114² O(21)+2·3·112 K. If k≠l there are four choices of the overlap, a factor two at the merged site and 1/2 at the lone L. If k=l there are two choices, and ∑ |rᵢ|sᵢ²≤224. The parity coefficient of LU² has magnitude K/2. Apply the parity fact and sᵢ²≤4 to that part.
* For i≠j and both touched use 8 Q(11,11) by the two possible matchings and two extra coefficients.

Additional parity lifts cannot decrease the costs of the other sites. The checker sums these bounds and also verifies D<1.4, M<353. In particular

    3740.4 ≤ E|Û_f|² ≤ 5779.6

by the two real directions, using the common single-site error and M.

## Predictable trace for the six diagonal blocks

Include the six diagonal 128 by 128 response blocks in the same exposure as selfgrad.md. Each k affects three **different columns**, so their diagonal products are additive in k even at a row boundary. The diagonal increments at one k are the weighted Gram matrices of the three individual digits minus their conditional expectations. The following is a joint upper bound for the sum of their conditional second moments in Frobenius norm, over all k,

    B_diag ≤ 70 + 8·10⁻⁶ ∑ᵣ Yᵣ,

where Yᵣ is the row maximum of biasprice.md. No independence between the three digits is needed.

First take L,U together without the fixed shifts. The low proxy 22 of column4.md gives E|L̂_f|⁴≤8(22·112)² by the parity decomposition there. Explicitly the within-parity signs give fourth moment ≤3 times their variance squared, with variance 21·112. The parity part has fourth root at most the sum over four length-32 blocks of 3^(1/4) times their separate standard deviations, by the independent fair bits within each block. Thus its fourth moment is ≤3·112² and variance ≤112. The within-parity signs are independent of the parity means. Expand their real fourth moment and average the directions as before. The real low variance is also ≥21·112.

For a fixed k put A_f=|L̂_f|²+|Û_f|². Thus

    E A_f² ≤ T=8(22·112)²+70·10⁶+8·9.2·10⁶,
    Var A_f ≤ D=T−(21·224+3740.4)².

The unweighted product at different frequencies f,g has conditional second moment ≤T by Cauchy, using A_f A_g. For cells in two different rows, regard the two products as an ordered pair in an orthogonal sum, bounded by the same Cauchy estimate. **For f=g at such a boundary do not subtract the squared sum of the means.** Use the T bound instead of D there.

Now restore the packed shift M of biasprice.md. By the cross covariance bound of martcov.md and the low and middle estimates above, take V=22·224+5779.6+2.4·224. The centered linear change in each frequency entry has conditional standard deviation ≤√V (|M̂_f|+|M̂_g|), by the triangle inequality and the variance of the sum of the two centered evaluations. The same holds with separate rows by summing their variances. For representatives ∑ |M̂_f|≤136 by the checker and ∑ |M̂_f|²=3584. For each frequency pairing g given by a fixed cyclic offset in the quartet, the sum of the shifted variances is bounded by

    L(x)=64x+4·136√(x V)+4·3584 V

with x=D on the same frequency and x=T on other entries or boundary cases. Multiply by 2 for conjugates, use 49/16 and 3/16 for the squared weights of the matching and remaining offsets, and divide by 10¹². The sum over the 1024 positions is less than 59.

For the high term write the packed high cell as y−(17/256)M+X+R, with y the high raw mean cell of biasprice.md, X the packed centered raw response divided by 256 and R=−pack(L+16U)/256. Let r₀ be the bound on the fourth root of E|R̂_f|⁴ obtained by adding the low and middle fourth roots with their coefficients. For X, each frequency has E|X̂_f|²≤224·6.86 by the raw covariance bound of martcov.md at K≤11·31². The sum of these second moments is ≤2816 by the trace in energyS.md. The linear forms of the donor digits have real fourth moment at most three times squared variance, by independence and sign expansion. Thus ∑ E|X̂_f|⁴≤3·224·6.86·2816. Put

    c=((3·224·6.86·2816)^(1/4)+64^(1/4) r₀)^4,
    U₂=(√2816+8 r₀)².

Then ∑ E|X̂_f+R̂_f|⁴≤c by Minkowski, so the quadratic part pays at most q=2·3.25·1024 c/10¹² for the total variance, by Cauchy over frequency offsets. For the linear term use the frequency-dependent second moment bound (√(E|X̂_f|²)+r₀)², whose sum over f is ≤U₂ and which is independent of k. First sum the power of each fixed frequency of y over k in a row, bounding that by Yᵣ. The fixed shift contributes at most Z=1024·57²(17/256)² to the sum of the six row maxima for its own powers. There are two transposed products, so the linear term costs at most

    d(√(∑ Yᵣ)+√Z)²,     d=8·3.25 U₂/10¹².

Add the three variance square roots and use weighted Cauchy. With α=8·10⁻⁶,

    B_diag ≤ (√59+√q+√(d Z))²/(1−d/α) + α ∑ Yᵣ.

The arithmetic checker uses the unrounded low-middle cost in this last formula.

## Original-law use

Let J_ZZ be the squared Frobenius norm of all ordered blocks of R on the first six rows. Include its diagonal blocks in both terminal H and the martingale. Write D₀ for the **sum of squared norms of the six initial diagonal blocks**, computed by conditional expectation of the individual digit Gram matrices at frozen translations and masks. In particular a product of two conditional means does not suffice on those blocks. Recompute A,F of selfgrad.md on the enlarged space with the actual predictable covariance matrices and actual increments. These are still terminal-direction costs. The off-diagonal trace B and initial J₀ retain exactly their earlier meaning.

With v=.0058, t=v/.248, the on-event comparison becomes

    E 1_good exp(t(J_ZZ−D₀−B−2t(A+F)−146)) ≤ 1.01².

Use all the conditions and exceptions of biasprice.md and additionally retain the three mask test indicators of this note. The tests involve only prospective masks. Drop them only after using the variance bound. The selfgrad.md proof is unchanged, with the same .189 and .0316 sign and phase weights divided by .248 and the high weight increased to .0274 divided by .248. Indeed v·6·(10.3·2.04+8)≤.0274·38. The extra high charge .008·2.70 is below 4v. Include 70v for the diagonal trace, giving the displayed price 72+4+70. A separate .06 weight pays B via bprice.md. Thus the log charge for the v part in radial.md is at most

    .248 log(1.01²)+v(146+139−192)

with v(J−J_ZZ+D₀+2t(A+F)) retained in the remaining .692 weight. No charge in this note proves the incidence of the pre-L2 conditions, the additional mask tests or the retained statistic.
