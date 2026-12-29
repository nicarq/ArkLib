# A low score coupled to the actual residual

Use [lastcolumn.md](lastcolumn.md)'s M comparison. This note prices its positive low integral for [actualprice.md](actualprice.md). All masks and digits are those of the stock experiment or their stated positive extensions. In particular the prospective mask supports are the colex prefix of size 2⁹⁸. We never replace this by the law on all supports of size 31. Use [lowerphase.py](lowerphase.py) and [lowfft.py](lowfft.py) with [onebody.py](onebody.py).

## Middle digits given a low digit vector

At one of the two low positions fix all but the four independent T₁ donor grids of lastcolumn.md. Write

    z₂ = t + Σ Cⱼ P xⱼ

with integer translation t, negacyclic convolution Cⱼ by the corresponding L2 mask, and P the real stock pack matrix. Let l and m be the first and second balanced base-16 vectors of z₂. At every possible l we claim

    | E[(15/16) g·m | l] − E[(15/16) g·m] | ≤ .01413.

For a coordinate i and n=1,…,8, expand the conditional harmonic exp(2πin mᵢ/16). Write ρ(a)=|sin(πa/16)/(16 sin(πa/256))| with value 1 at multiples of 256. The harmonic is exp(−2πin lᵢ/256) times the character of z₂ at n eᵢ modulo 256. Fourier expansion of the condition l introduces shifts 16v with v modulo 16. Use one representative per coset of the common kernel of PᵀCⱼᵀ modulo 16. Indeed l is uniform on a coset of the joint image, and for possible l all terms within a kernel coset agree after including the phase of l. The absolute product at such a shift is

    ∏ⱼ ∏ₐ ρ((Pᵀ Cⱼᵀ (n eᵢ+16v))ₐ).

Each Cⱼᵀ is invertible over powers of two by odd support. The kernel is contained in the multiples of eight by the singleton and two-site packing blocks of [Stock.pack](../StockSource.lean).

For v nonzero modulo eight, fix its reduction and sum the absolute products over lifts. Their four output flips determine distinct representatives. Bound by allowing all possible flips separately for each donor. A singleton can change by 128 and on a pair both characters change by 128 together. Hölder over the common nonzero reduction takes the fourth root of each donor's sum of fourth powers. In each donor Cⱼᵀ permutes the reductions. If a singleton or pair contains no occupied entry of Cⱼᵀ eᵢ, a nonvanishing term there requires both reductions zero. In fact on a pair the two input residues have to permit simultaneous zero after addition and subtraction and the common flip. At an occupied singleton with reduction i the price is

    Σₜ ρ(n+16i+t),     t=0,128.

At a pair with one or two occupied positions it is

    Σₜ ρ(n(1+c)+16(i+j)+t) ρ(n(1−c)+16(i−j)+t),

with c=0,1 respectively. Permuting and negating coordinates as needed is harmless by symmetry in the sums and at reduction zero. Thus the product of the local fourth-power sums less the contribution at all reductions zero gives the per-donor bound. Maximize over singleton count s, singly occupied pair count p and doubly occupied pair count b with s+p+2b=31. This is the tail in aliases(). Upper factors can be used even in taking the difference, since they expand over the same nonzero reductions.

It remains to sum v=8a with a binary. For one donor the singleton flips are the singleton entries of Cⱼᵀa, and each pair flip is the parity of the two entries there. Unoccupied sites cannot flip. Doubly occupied pairs cannot flip since one frequency is zero. Write r=ρ(n), q=ρ(n+128), u=ρ(2n). Relative to the unflipped majorant r^(s+2p)uᵇ a singleton flip pays q/r and a pair flip pays its square. Throughout, r,q,u can be the common upward bounds in the checker. Use the polynomials before division if u=0.

Let Hₖ be the binary cyclic ideal divisible by (1+X)^(128−k) in length 128. Outside H₉₆ every donor has some flip. Indeed zero flips imply divisibility by 1+X³², preserved by these convolutions. The parity of **all flips** equals the parity of a in each donor since the support weight is odd. Each singly occupied pair contributes one flip to this parity even though its price is squared. The generating polynomial in a marker z is (r+zq)ˢ(r²+zq²)ᵖuᵇ. Take the half-difference of the evaluations at 1 and −1 for the odd sum, and their half-sum less the empty term for the nonempty even sum. In each case multiply the four corresponding bounds. Inside H₉₆ every Cⱼᵀa has even parity in each class modulo 32. In a block at a fixed index modulo 16, number the eight entries by 0,…,7. The parity on 0,2,4,6 makes the flip on pair 2,6 the sum of the two singleton flips. Thus with t=q/r the singleton choices cost at most 1+t²+2t³ when both are occupied, at most 1+t³ with one occupied. The latter squared is at most the former. The flips on pairs 1,7 and 3,5 agree, costing together at most 1+t⁴ when both pairs can flip. An unpaired such choice costs one. This gives short in the checker by taking as many complete groups as possible. Bound the contribution omitting all-empty flips by telescoping the product of the four sums. This costs at most four times the largest excess times the cube of the largest short. These estimates allow the four flip patterns to be chosen separately, an upper bound since their tuple determines the common kernel coset.

The alias bounds above are paid twice for the conditional and unconditional harmonics. At v=0 the only dependence on l is its initial phase. The coordinate lᵢ has mean −1/2 by [column4.md](column4.md). Relative to the phase at −1/2 the conditional deviation is at most d=2πn·7.5/256 and the unconditional one is at most d²/2 by Taylor expansion. Multiply by the unflipped product. The absolute nonconstant Fourier coefficients of the middle digit are 1/(2 sin(πn/16)). Summing harmonics with conjugates, then using Σ|gᵢ|≤.014163, proves the claim. All trigonometric intervals come from [certificate.py](../l3/certificate.py).

## The column inequality

Use p′ for the exterior low power in actualprice.md, x=φ/p′, T=38/39, E=εT, C=1025+1/(39ε), with ε from that note. Take D=.08, a=.07, b=.04 and h=1−a−b. At a column j in M write the actual raw vector z=A+η, where η is the sum of the centered inputs from Y,O and the two low positions after their L3 convolutions and packing. A is now fixed with the other readings and the prospective masks. Use the balanced residue vector r of z modulo 32. All coordinate costs have weights w=1,2 from [e4.md](e4.md).

Complete a square separately at each coordinate to obtain

    C r² − 2T z r − E z²
      ≤ (C+T²/(D+E)) r² − 2TD A r/(D+E) − ED A²/(D+E) + Dη².

The first three terms, multiplied by xw/h, give the log of a function f(r). The final exponential has Hölder weight a. Each centered digit input has proxy 22 by column4.md. The four independent maps have squared weighted norm at most 3234 each by [leafplane.md](leafplane.md) and squared Hilbert-Schmidt norm 12152 each. Gaussian linearization gives the cost det of delta() by bounding −log(1−s) with its upper chord from zero to 2Dx·22·4·3234/a.

Give weight b to the two local raw and low parts of the scalar and weight h to f together with the two middle parts. Normalize by the ordinary integral of the two scalar factors. Its log is at least the sum of their means. For L bounding the three absolute scalar coefficients λᵢ, the log expense remaining from the scalar is at most

    2·.01413 L + (15·.014163·(15/16)L)²/(4h) + .000073 L²/b.

Indeed conditional on the two low vectors the middle parts have the displacement just proved and range at most 15·.014163·(15/16)L each. Apply the bounded-interval estimate separately. For each raw and low sum the square root of its proxy divided by L is bounded by

    √(22 Σgᵢ²) + √((85/4)·2·4·31² Σgᵢ²)/256

by Hölder and the convolution norm, using Σgᵢ²≤1.759·10⁻⁶ from [linear4.md](linear4.md). The two positions are independent. Thus the remaining h-power integral uses the original low digits. Given their parities they are independent within each vector, uniform on their eight possible values at the site. We require no comparison of middle digits to a uniform grid.

## Fourier bounds for the shifted square

Put y=(x/h)(C+T²/(D+E)) and Φ(s)=Σ_{r=−16}^15 exp(sr²)/32. With R=TD A/(D+E), f is bounded by

    exp(wy r² − 2wx Rr/h − wx E R²/h).

First clip A at 16T/E=16/ε in the **original** expression for f, where the maximum over r of the magnitude of its optimizer is 16T/E. Then relax the penalty as displayed. Write I=(x/h)/(E−962x/h). Divide by Φ(wy) exp(wI). The constant Fourier coefficient is then at most one. Indeed the mean under exp(wyr²) has magnitude at most exp(256wy)/2≤1 since all but the endpoint pair off. Use the bounded-interval log estimate with range 31 and optimize in R, using 4·31²/8≤481.

For every schedule trial, y≤.00126 and 32x/(hε)≤.0035. For the normalized function the following bounds hold.

| Quantity | w=1 | w=2 |
|---|---:|---:|
| sum of absolute odd coefficients | .23 | .50 |
| sum of absolute nonzero even coefficients | .28 | .28 |
| absolute coefficient at 16 | .01 | .01 |

For these three bounds omit the penalty and the extra exp(wI) in the denominator. The checker encloses the transforms of exp(sr²+tr)/Φ(s) for 0≤s≤.00126w and |t|≤.0036w. On the grid of steps 60·10⁻⁶ and 200·10⁻⁶ it uses 24 Taylor terms after the constant at absolute arguments below one. At scale 10¹⁴ the tail costs below one unit and rounded Horner products cost at most three more by the reciprocal factorial sum. The denominator subtracts ten units per digit. For each transform component the rounded cosines have error at most two units. The addition of 1000 units on the sum covers all products and rounding before the upward norm. Between nodes, bilinear interpolation of each unnormalized coefficient and of Φ costs at most

    err=(3/8)((60·256·10⁻⁶)²+(200·16·10⁻⁶)²)

by the two second derivatives and the linear interpolation error. The interpolated denominator is at most Φ(s)(1+err), since Φ≥1. This proves the tests in fourier().

## The surviving frequencies

Use a frequency vector d modulo 32 on the 128 residues, and denote by C the convolution of a contributing L3 mask. For either full grid Y,O, nonvanishing requires every entry of PᵀCᵀd to be odd or zero modulo 32. Each odd entry costs at most .638. For a low digit grid at fixed parity the corresponding requirement is odd or zero modulo 16 with price .641 per odd entry. These follow from the geometric sum on 16 or 8 letters.

If d is even, the Y condition implies d=16v by invertibility of Cᵀ and the packing blocks. For binary v the condition gives v in H₉₆ as above. Sum absolute terms including zero using even parity on each of the 32 classes. The price is at most (1+6·.01²+.01⁴)³²<1.02.

For v=d mod 2 nonzero, each binary image Cᵀv must have no pair doubly occupied. Indeed a pair of odds would require both their sum and difference to vanish modulo 32 or 16. Put m equal to the number of occupied singletons plus twice the occupied pairs in that image. These count the odd factors. Denote them by m_Y, m_O, m₁, m₂. For this v, with i ones at single-weight positions and j at double-weight positions, bound the sum over lifts by

    1.01⁴⁸ · .23ⁱ .50ʲ · 1.28^m_Y · .638^(m_Y+m_O) · .641^(m₁+m₂).

Use zero for any forbidden image. To justify the lift count, first sum over the odd coordinates after bounding the rest uniformly in their values. On the untouched Y packing blocks Cᵀd must vanish modulo 16. The corresponding binary equations have rank 128−m_Y before fixing the odd coordinates. Among the even coordinates choose a maximal independent set of columns. There are at most m_Y other even coordinates, summed at price 1.28 each. The chosen coordinates are determined modulo 16 by successive lifting with the same independent columns. For their last bit use the original Y equations on these untouched blocks modulo 32. Applying Pᵀ loses at most 48 binary ranks on the chosen columns, one per pair. Sum over at most 48 free positions. Each has just two possible lifts at distance 16, of total mass ≤1.01 by the table. All others are uniquely determined and cost at most one. This uses the already fixed low bits, without any assumption of independence of lifted frequencies.

## Averaging the mask supports

Let B be the sum of the last display over nonzero v. For each of the three disjoint pairs of low rows the same B applies at most six times, since j modulo three chooses that pair. Fix the Y and O supports arbitrarily. For two independent low mask supports the checker proves

    E[(1+B)⁶−1] < 1.2·10⁻¹².

Here the masks are those of L3, distinct from the four L2 masks used in the displacement bound. Write Bₖ for the contribution of Hₖ outside Hₖ₋₁. For v there, multiplication by v has rank k. The probability of any one output for a random low support is at most fibers(k)/2⁹⁸ by [classes4.py](classes4.py). This uses only the maximum weight-31 count in a coset of the kernel, allowing all such words before dividing by the actual prefix size. Indeed the weight enumerator evaluated at any 0<t≤1 is maximal on the zero coset by Fourier positivity of t to the Hamming weight.

For an integer r=1,…,6 put h₀=4/5. Write A_v for the displayed lift price without the low factors, L_v for their product, zero on forbidden images. Hölder gives

    Bₖʳ ≤ (Σ A_v L_v^h₀)^(r−1) Σ A_v L_v^(r−(r−1)h₀).

Bound the first sum uniformly and take expectation only in the last. For the uniform sum each of the four binary multipliers permutes the stratum. Arrange all five nonnegative arrays decreasingly to upper-bound the sum of products, by intersecting their superlevel sets. The Y price .638·1.28 is below one, so all image arrays are sorted by the same m with forbidden images last. For the second sum apply the same rearrangement to A_v, and bound each expected low factor separately by the fiber estimate times the sum over the allowed outputs. The checker uses .702 for .641^(4/5) and .916 for .641^(1/5). Finally sum the resulting r-th roots over k by Minkowski before raising to r. The floating trial roots are verified by rational powers. The last check sums all six orders with their binomial coefficients.

For the two enumerations use the basis (1+X)ⁱ, 128−k≤i<128. Group coefficients by residues modulo four for the input counts. If k=4h+a each of the four length-32 groups independently has H_h of length 32, with possible shifts by its next basis vector. The flags of these shifts range over the span of powers 3,2,…,4−a of 1+X in length four. This follows by factoring off powers of 1+X⁴. For the output counts group instead modulo 16. With 128−k=16n+a, powers n+1,…,7 of 1+X¹⁶ are unrestricted within each group and the flag of power n ranges over H_{16−a} in length 16. Enumerate each eight-position packing block, rejecting double occupancy. Subtract consecutive enumerators for the stratum. These are input_counts() and output_counts().

The remaining linear fields for each low mask row are first-harmonic fields, including the contrast fields. For any fixed support and field of norm b, each site has magnitude at most √(2/128)b. Average the signs. The tangent to log cosh(t) as a concave function of t² at t=2.02 gives a total log price ≤11.5+pb²/2 for **every** simple activity rate p used in [tiltfield.py](tiltfield.py). The inequalities are in sign_price(). Expand the product of the three factors (1+B)⁶ as one plus the excess on each chosen subset of pairs. On those pairs alone pay 11.5 for each row before averaging their supports. The remaining low rows keep their ordinary rates. The bound is uniform in Y and O supports, even if those rows carry marks. Thus the entire extra log price is at most 3 exp(23)·1.2·10⁻¹². Together with the extra .0131 in lastcolumn.md this fits .06.

In particular the column cost used in delta(), before the power p′, is det plus the scalar expense above plus

    h(32 log Φ(y)+96 log Φ(2y)+224 I+.02).

Indeed (1.02+B)^h≤exp(.02h)(1+B). The individual column cost is counted 16 times and the .06 only once. This leaves the ordinary simple activity and clipping integral with the pure scalar price.
