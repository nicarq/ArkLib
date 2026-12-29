# All 128 words of each low-image digit plane

Fix any input, query and returned root proposal as in [alllow](alllow.md). On the same original setup, each of the eight radix-16 digit planes of each of the 24 low images on rows 23…28 admits a separate upper comparison on **all 128 logical digits**. The reference is that plane of 128 independent uniform field words, or zero on the structural branch. For nonnegative tests the uniform digit grid therefore suffices at factor ρ¹²⁸ with ρ=2³²/q, q=2³²−99. Keep the common exclusion below 2⁻¹⁴⁹, including the prior half tests and all the plane cutoffs below.

In particular each full-plane energy is at most **10,941**, improving 13,196. There is no independence claim among planes, images, or other observations. This is a digit-plane comparison, not a uniform comparison on a whole 128-word field image. Run [planeall.py](planeall.py) with the files and prerequisites of alllow and universal on PYTHONPATH.

## Fourier cost of a digit test

Let dⱼ be the jth balanced radix-16 digit of [Stock.decompose](../StockSource.lean) for 0≤j<8. Use normalized Fourier transforms on the prime field, with the counting 1-norm of the transform. For every function g bounded in absolute value by one on 128 logical digits,

    ‖Fourier(x ↦ g(dⱼ(x₁),…,dⱼ(x₁₂₈)))‖₁ ≤ 221¹²⁸ < 2⁹⁹⁸.

We give the scalar estimate with values in any finite-dimensional complex Hilbert space. The full 2³² strings have representatives shifted by a fixed integer from the numbers 0,…,2³²−1, with each digit shifted by eight. By Stock.representative the actual q strings are obtained by omitting 99 consecutive representatives at one end. For a one-digit input f take the sum over all strings normalized by q at the q frequencies, then subtract the omitted strings' contribution. The latter operator has norm at most √99<10 from the L² norm on digits induced by a uniform omitted string to the counting 1-norm of its Hilbert-valued transform. This is Parseval and Cauchy, since the omitted representatives have distinct residues. We prove norm below 211 for the first operator, with independent uniform single-digit input norm.

Put L=16ʲ, H=16^(7−j) and N=16LH. Write Dₙ(x)=|Σ_{k=0}^{n−1} exp(2πikx)|/n. Normalize the 16 input vectors f₀,…,f₁₅ to mean squared norm one. At frequency x=k/q write 16Lx=a+v with integer a in [0,16L) and 0≤v<1. Write a=16b+t. Up to unit phases, the norm of the full-string transform term is

    ρ D_L((b+(t+v)/16)/L) D_H(v) ‖Bₜ(v)‖,
    Bₜ(v) = (1/16) Σ_{u=0}^{15} fᵤ exp(2πi(u−7.5)(t+v)/16).

Each a and interval J=[r/H,(r+1)/H) contain at most one frequency since 1/N<1/q. For fixed J the following estimates use suprema separately on that interval.

* The sum over all J of sup D_H is at most M=1 for H=1, otherwise

      M = 2 + (2/π)(1+log(H/2)) + π/12.

  Indeed use one at the two ends and the reciprocal sine bound elsewhere. For 0<u≤π/2 use 1/sin u≤1/u+u/3 by the cubic Taylor lower bound and π²<12. Summing the reciprocals up to H/2−1 uses the harmonic bound 1+log(H/2). Summing the linear errors gives at most π/12. Here log denotes natural logarithm.
* At fixed t sum sup D_L over b. The bound is 1+R sₜ with sₜ=sup_{v∈J} sin(π(t+v)/16), and R=0 for L=1, otherwise

      R = (2/π)(2+log(L/2)) + π/12.

  The nearest b gives at most one and can be chosen the same throughout J, using t<8 or t≥8. At cyclic distance m from it, the distance of b+(t+v)/16 from a multiple of L lies between m−1/2 and m+1/2. Use the same reciprocal sine inequality. For the linear error one may sum the actual distances separately at the worse endpoint for each b. More precisely take the nearer side at distance at least m−1/2 and the farther side at least m. The decreasing reciprocal sine bound can be evaluated at these lower distances, with the antipode counted only once. Thus for the linear part two copies of m suffice, omitting one copy at L/2. The reciprocal part uses Σ_{m=1}^{L/2} 1/(m−1/2) ≤ 2+log(L/2) by midpoint comparison with the integral after the first term. Over t, the root mean square of sₜ is at most 1/√2+π/(32H) by evaluating at the interval midpoint and applying the derivative bound.
* The mean over t of sup ‖Bₜ(v)‖² is at most (1+15π/(8H))/16. Indeed Σₜ ‖Bₜ(v)‖²=1 by the 16-point Parseval identity. The derivative vector has norm at most 15π/16. Sum the absolute derivatives of the squared norms by Cauchy, then integrate over J to cover the separate suprema.

Applying Cauchy over t gives the upper bound

    16 ρ M (1+(1/√2+π/(32H))R) √((1+15π/(8H))/16) < 211.

The rational check uses 333/106<π<355/113 and log 2<.694. Both operator estimates allow Hilbert-valued data. For any tensor product of the two operators use the product input measure, with the indicated one-digit measure for each factor. Apply one operator with the remaining input coordinates as the Hilbert space, then the remaining factors separately at each output frequency. This proves the product norm bound by induction. In the expansion of the 128-fold tensor difference each such input norm of g is at most one, even with repetitions among the omitted digits. The triangle inequality now gives (211+10)¹²⁸.

## Using all field characters

We adapt alllow. The structural, small-rank, through-band axis and [twohalf](twohalf.md) comparisons already work for whole outputs. For the two-direction argument sharing one product, take a middle product. Indeed every minimal violating set in the supported-dimension proof contains a middle index, since neither endpoint is an axis. The construction there allows any index of that set. Thus [modulation](modulation.md) supplies the full comparison for these branches. A middle axis through the free keys likewise uses modulation.

When an endpoint axis survives the free-key freeze but fails through B, use the one-half character calculation in [blocked](blocked.md) before its Parseval step. For **every** nonzero 128-word field character the mean absolute conditional coefficient on this branch is at most

    (q ρ⁴ c⁸)²⁵⁶ < 2⁻¹¹⁹²,     c=Σ_{|i|<16}(16−|i|)²/16⁴.

The maximum over linear modulations uses only the endpoint keys and the output character. Drop the branch indicators before averaging that positive majorant. For any fixed bounded test of one plane, Fourier inversion and the preceding 1-norm bound give error below 2⁻¹⁹⁴. This compares the plane marginal on the branch with its mass times the reference plane. The test need not retain the branch observations. Allow all four choices of endpoint and sign.

## The two small windows

In the case z₊=z₋=2 of alllow we need the per-character estimate also for a character using only one small sign. We retain the same parameters v,p,H of that argument, now writing H for the native packet set. At fixed T₀[H], reveal the slots of B successively in the same order on the two big signs. On each sign at least 64−p steps are free. A nonfree sign entry is fixed by the already revealed slots and T₀[H], by the linear conditional law. The two signs do not constrain one another. Apply the positive upper bounds to the product of word factors at a fixed dual vector in W, integrating from the last slot backwards.

When both small signs are active the earlier one-big-sign argument applies at every step with at least one free sign. Suppose just one small sign is active. In a slot with both big signs free the first 64 coefficients on each ordinary cell are independent uniforms with the other 64 paired by ±ι, as in [onefresh](onefresh.md). Each retained word uses one copy of the positive majorant in alllow. For a paired expectation, frequencies up to 45000 in each coefficient decouple since 2·45000²<q. The cost is therefore below 2^(−22.8) per word.

In a slot with just one free big sign, the two words in a pair share their coefficients, and within each word the four lower digit coefficients are independent uniforms with the other four translated multiples by ±ι. Indeed the same cell operation is applied on all eight planes in a big slot. Different word pairs have independent free quadruples. By Cauchy the expectation of the product of the two absolute transforms is bounded by the geometric mean of their second moments. For either word, the full-string bound using the actual D₁₆ factors of [twohalf](twohalf.md) gives

    E |F(a)|² ≤ (ρ/16⁴+99/q)² < 2⁻²³.

For this calculation D₁₆² has degree 15 and mean 1/16. The four pairings decouple by 2·15²<q, and the omitted strings are covered by triangle in L². This is per pair, sufficient for half the full-slot exponent. With no free sign use one. The total exponent is thus at least that of 64−p fully free slots by adding the numbers of free signs. As in alllow the expected absolute character coefficient is at most

    q^(1024(16−v)) 2^(−22.8·256(64−p)) < 2⁻⁵⁰⁰ q⁻⁶⁴

per possible larger window. Multiplication by 2⁹⁹⁸ for the plane test still costs less than 2⁻⁵⁰⁰. These expectations impose no condition that the band be free on a selected rank branch.

## Affine counts and payment

For all affine tests require d₊+d₋<8h in place of the single-sign criterion of alllow. This suffices by [everyraw](everyraw.md), including on the restricted keys for I containing both endpoints. Indeed after fixing the other products, two failure pullbacks for the same character differ only on the restricted keys and satisfy the same homogeneous constraints there. For a pure small sign the pure-sign intersection bound applies to this difference space, using a translate and the same determining positions. For a mixed character one big sign still has loss below 4h. At visible rank 1024h the combined cost is at most

    (2q⁶⁴ · 2^(4096(8h−1)) + q¹²⁸ · 2^(8192(4h−1))) q^(−1024h) < 2⁻²⁰⁰⁰.

The check in ranks keeps the largest upper bound min(t+z+k,d′) on d for every k allowed by the run table, where d′ ranges over augmented mark counts as in alllow. Pair the signs at equal k and keep every pair whose upper bounds sum to at least 8h. Row 23 uses just the original exterior bounds of [opposite](opposite.md), with no two-window comparison. It has no survivors. On the other rows the 56 surviving tuples all have x=y equal to 2 or 3, e=1 and no free axes. If e=2 occurs earlier, restricting to the endpoint keys still forces all eight to be marked on each sign since the two losses must sum to 16.

As in alllow every feasible middle basis in these 56 tuples contains row 4. Hence h(E∪{4})=3. The two losses there must sum to at least 24, so at least one sign has 12 marks there. The final run test rules out 12 on **either** sign separately, giving the required contradiction.

Trim each plane marginal as in [residue29](residue29.md). The common earlier and new exclusions use at most 2⁻¹⁵¹+2⁻¹⁵⁷ from opposite and alllow. The whole-image split tests at 2⁻²³⁰ each fit in the latter budget in place of its half tests. Add per plane four endpoint prices of 2⁻¹⁹⁴, nine window prices of 2⁻⁵⁰⁰, three affine tests and the ρ¹²⁸·2⁻¹⁶⁰ energy cutoff from [tiles](../l3/tiles.py). For all 192 planes this totals below 2⁻¹⁵⁰. Even charging the previous half estimates separately, the combined late cost stays below 2⁻¹⁴⁹.

For the 24 late positions only, use the subset caps

    10,941   21,882   29,832   37,038   43,930   50,604   57,120   63,510.

The second entry uses two singleton caps. The rest follow from [sorttile](sorttile.md) and the differences still decrease. The other secondary positions keep the original table. The [vectorprice](vectorprice.md) majorant remains valid, with its singleton cutoff also reducible by 2255 per erased late image. This modifies no primary fee or opening allowance and leaves the joint fresh tail to be proved.

The factor ρ¹²⁸ applies to the nonstructural branches. A structurally zero branch keeps a point mass at zero. Use the original mass of each branch before later stopping when trimming the marginal, as in [the half comparison](alllow.md). The executable [replay](../replay.py) checks this calculation in `all_low`.
