# Individual response frequencies through rank 65,536

[The large-rank argument](seedlarge.md) and [assembly](allseed.md) handle the remaining frequencies. Use the common prior specified there, with neither late B₁ rank indicator imposed.

Work at the weak root lift with the five-row comparison of [noM.md](../terminal/noM.md). Fix a returned root proposal. Let λ be **one** nonzero frequency on the 48 products from Z₂ and use the seed map Π=Πλ of [seedprice.md](seedprice.md). Measure its prime-field rank d on the kernel of F, using big slots [16,256). For

    d ≤ 65536

the contribution of this frequency in the response integral has absolute value below 2⁻⁹²⁷⁰ times the centered deterministic bound 2⁹⁷⁰ of seedprice.md, before multiplication by its polynomial coefficient. This covers every frequency supported on any one response row, or having total rank at most two on the two small signs. It also covers higher ranks with the specified loss on F. It does not require a single common exposure for these frequencies. All 48 polynomial factors together cost at most 2⁷⁸⁷² in absolute Fourier sum. The remaining frequencies need a separate estimate.

The following proofs use [rawpin.md](rawpin.md), [pin45.md](pin45.md), [tilt9.md](tilt9.md) and the centered polynomial and response continuation of seedprice.md. The arithmetic is in [fixedseed.py](fixedseed.py). All probabilities are taken on the prior or the stated submeasure, with first-passing domination. The root substitution and its exclusion are made once on a **positive** integral. As a result the prefix and the independent raw T₀ grid used to price later tests are the earlier auxiliary law. For signed integrals use that law with the actual field Y products. Extending Y to a longer grid by positive domination in one of those integrals would be incorrect.

## The integral

Use the prospective L1 and L2 masks before expansion. The L1 range decision uses only X₁, so it can be retained throughout. The L2 range extension, the deterministic shift in the trace, the point estimate and outer Hölder are as in seedprice.md. Keep the original U, X₂, Y₉ and V at this stage. In particular the only T₂ readings retained are the row-9 products. Neither D₂ nor T₂ is needed for the tilt of Z. Drop the D caps involving Y before expanding. Keep only earlier restrictions measurable from data preceding the 43 readings below. The constant term of the expansion uses the **whole** comparison in tilt9.md after forgetting Π, with aggregate grid cutoffs restored as in seedprice.md. The conditional rank tests involving λ are only used on the nonzero term.

At fixed earlier data preobserve endpoints T₁[65],T₁[109] and let Y=T₁[66:109]. Retain Π. The remaining unknown X₂ data are Y, the upper A₁ (2047 nontrivial words), and the two late formal B₁ products (511 words each). Fix the latter two to provisional values and expand the equality with the real B₁ pair using normalized additive characters ν=(ν₂,ν₃). Thus on taking absolute values one **averages** over provisional values and sums over ν. At the indicated values all other X₂ data are calculated as in Stock.foldParts. No cost for the number of provisional values is due.

## The rank split

Let H₂,H₃ be the 256 by 256 Hankel matrices of ν. At a given ν, the coefficients of the resulting B₁ phase on fresh digit letters of Y are given by H₂ applied to every setup chunk on [88,216) and H₃ to those on [16,216), and by already held slots. Call these the coefficient maps. The residual contribution, including products 65 and 109, is one further scalar with fixed multipliers after observing the endpoints.

Take R to be the rank increment of the coefficient maps on [16,256) after F, Π and the 6140 ordinary scalar readings in rawpin.md. These are the 6651 charges of pin45.md except for formal D₁. Their direction maps are fixed in the T₀ variations. Compute R before imposing the endpoints, D₁, the residual scalar or any of the 43 interior equations. The cutoff is 17152.

**Large R.** Add 17152 independent scalar tests from the coefficient maps to the raw rank comparison in rawpin.md. Test Y through those directions at a cost less than 2⁻⁴²⁰⁰⁰ per ν, already including the endpoint estimate. On success Y is uniform on the earlier affine fiber, and the selected independent tests retain at least

    17152 − 4096 − 511 − 1 − 2047 = 10497

independent scalar directions after all Y and A₁ values. Indeed fixing both endpoints, D₁ and the residual scalar loses at most the first three amounts. Surjectivity of Y through the tests preserves the remaining image. The upper A₁ map in the directions is determined by Z₁ before Y and can cost at most 2047. The test values are not held in this last integration.

Average the B₁ phase over those directions. It vanishes unless its linear part on the kernel vanishes. As a condition on all fresh raw digits this is a linear system of rank at least 10497, since transposition preserves rank and the digit letters in the two slices are disjoint variables. The condition does not require fixing A₁ to price it. The map on directions does not use its observed value. Extend the **probability of this condition** to the full 43-product grid at density below two. Its probability is ≤2·16⁻¹⁰⁴⁹⁷ by independent pivot letters. The other factors, including the λ character, are constant along these directions. After summing over at most q¹⁰²² pairs the incidence and rank failures together cost <2⁻⁹²⁷⁵.

**How many small R pairs there can be.** Restrict either coefficient map to all 128 big slots [88,216). The initial dimension after F is at least (128−65)·2048. Impose Π and the other 6140 equations. Intersect the kernel with its inverse rotation by one 128-word chunk. F and Π are invariant under this signed rotation, so the new dimension is at least

    M = 63·2048 − 65536 − 2·6140.

At rank t=256 the Hankel kernel is zero immediately. If one Hankel rank t lies in [128,256), the two rotations' tests together detect all 128-word chunks. In detail the homogeneous divisor G of degree t divides each adjacent pair of chunks as a single polynomial of degree ≤255, including the rotated pairs. Alternating the relations around a big slot shows that G divides the product of each chunk with the homogenized big modulus, up to a possible sign. This also follows at the endpoint at infinity by using the homogeneous shift. The big modulus is coprime to G by the factor degrees, so every chunk is zero. This gives R≥M/2. For t<128 the two rotated tests likewise detect all chunk remainders modulo G. When G also misses the small ring factors, the shortening argument of complete.md at width 128 gives R≥Mt/256. The bound already reaches the cutoff at t=86. Here the kernels use complete equations on chunks, as in [pin45.md](pin45.md). Indeed Π=0 states that the sum of the products with the small-ring dual multipliers pairs to zero against every packed logical input. Since packing is invertible over the prime field and the coefficient pairing is perfect, this is a full small-ring equation in every column, even when it is redundant. The formal tests with incomplete outputs are imposed afterwards by the two dimension subtractions above. All rotation comparisons are with restrictions of the original map, so the two individual ranks are each ≤R.

For R below the cutoff both individual ranks must therefore be ≤85, or in [86,127] with a divisor containing one small sign. For a fixed such rank the count in the latter case is at most 8q^(2t−64), by choosing the sign, the remaining projective divisor and a sequence for that recurrence. At positive unrestricted rank use 4q^(2t). Including the zero sequence, squaring the sum gives fewer than 2¹²¹⁷⁰ possible pairs. This larger deterministic list works even when R itself depends on retained observations.

## Small R with actual field digits

At fixed ν impose the full coefficient maps and the residual scalar. Their cost is bounded in the last section of rawpin.md by the rank budget 88828 with the extra scalar. The discarded mass per ν is below 2⁻²¹⁵⁰⁰. On the surviving leaves the 43 products are uniform fields, with all the indicated readings retained. Replace A₁ by a provisional value too, expanding its equality. The constant cancellation on the remaining uniform directions holds unless this A₁ dual vanishes there at fixed Y. The rawpin conclusion now gives a common Hankel sequence of rank below 230 among the 43 rows. The sum over all possible sequences costs <2¹⁴⁶⁶⁰. For each sequence the induced phase on Y is a linear phase prescribed by the masks and that sequence. The intercept may be arbitrary and disappears on taking absolute values. All surviving twists after writing the field values in radix 16 are therefore linear in individual letters. Their coefficients from A₁ are independent of the seed and their coefficients from B₁ are exactly the specified chunk readings. This step uses neither a uniform upper product nor a rank claim after fixing it.

Take the active row i and one active band b of λ as in seedprice.md. Use 170 consecutive triples in this row. For column k, donor d=24,…,28 uses the ordinary address

    a = 1024d+k−15808,
    u = a−128·(55 if a<82·128 else 82)

for its B₁ coefficient. The whole width-256 chunk is at addresses u and u xor 1. At most two of these five donors have floor(u/512)=b. Choose three of the others deterministically for each k. For those three all B₁ twists are determined by the setup outside band b. Other digits can be fixed before taking absolute values. Their phases disappear. In particular the residual translations from other donors can use the whole band. The chosen three twists may differ from site to site.

To obtain independent letters on a signed term, extend all 43 field products to their digit grids with the **exact indicator** of a valid word. Expand the indicator as a product of one minus the indicator of any of the 99 invalid words. Each selected invalid word is fixed to one of its 99 values. Its eight letters are fixed, and all remaining letters are independent. This is inclusion and exclusion under a finite sum. It costs the usual extension density and the weight 99/2³² for every such word. Recompose all words modulo q for the linear twists. On the extended domain apply the same explicit digit formulas to all other terms, including the actual selected letters in their prescribed positions. Only equality at valid assignments is required.

## Cancellation with three linear twists

Under the original prior, average over band b only after removing all translation phases in the column bound. The fixed λ[i,b] is nonzero, and one or both small signs are active there. Conditional on all other bands by surjectivity onto each active factor and the equal sizes of the fibers of a linear map, the three functional values γ₀,γ₁,γ₂ have independent uniform laws on translates of the same image. Consequently θ,α,β of seedprice.md also do, independently. The averaged bounds below are uniform in the translates. At each of the 170 columns the contribution uses a different triple of addresses in b.

For the periodic weight use the same bound as in seedprice.md. At each frequency shift apply Hölder with third powers over θ to the three remaining donor transforms with their arbitrary linear twists, fixed outside b. With n independent letters on a donor the second and fourth moments are bounded by 16⁻ⁿ and (513/12288)ⁿ, by exactly the unit calculation in that note. The fixed letters cancel on taking differences. Cauchy bounds the third moment by the square root of their product. The per-column cost of the three transforms for 128 free digits each is therefore

    (513/(16·12288))⁶⁴.

Each fixed letter loses a factor ≤(16·24)^(1/6). At most eight are fixed per word, with cost ≤2¹². Thus the total correction from the signed field calculation including the extension density is ≤((2³²+99·2¹²)/q)^(43·2048) < 2¹⁴.

For the low and middle phases a sharper Fourier sum than Parseval is useful. Write D(x) for the absolute normalized sum on 16 consecutive integers at real frequency x, and L(x)=Σ_{j<16} D(x−j/16). At a logical site with phases a,c the sum over the 256 frequencies is exactly

    J(a,c) = Σ_{j<16} D(c−j/16) L(a−j/256).

This uses z=l+16m modulo 256. For any uniform translate of the q-grid, E L² < 4.8. In detail let t be the fractional part of 16x. Summing the signed Dirichlet kernels on 0<t<1 gives, also at the endpoints by continuity,

    L(x) = (1/8) Σ_{m=1,3,…,15} cos(πm(t−1/2)/16) / cos(πm/32).

The sign on the j-th numerator at points (j+t)/16 is (−1)ʲ. The finite geometric sum gives the displayed denominator. The expression decreases with |t−1/2|. The checker partitions [0,1/2] into 128 intervals, counting their reflections as well. For each pair the probability is at most 1/128+2/q. It uses 3.1415926<π<3.1415927 and alternating Taylor bounds through degree 12 above and 14 below. For independent q-grid translates a,c, weighted Cauchy in j now gives E J²≤4.8².

After applying the transpose of packing, one active small sign gives 64 independent pairs of functional coordinates, with each coordinate marginal uniform. Indeed on the sign x±ιy with ι²=−1 the paired logical map is uⱼ↦uⱼ−(±ι)u₄₋ⱼ for j=1,2,3 and u₀↦u₀, up to the fixed reindexing. It is invertible. Thus its transpose carries a uniform functional to a uniform one on the 64 sign coordinates. If both signs are active the full vector is uniform. Apply Cauchy within each pair to bound the averaged sum over all sites by 4.8¹²⁸. This average is independent of θ. Multiplying by the three-transform cost and the periodic energy bound leaves less than **2⁻²⁴⁹ per column**.

Drop any remaining restrictions in the absolute envelope and use the unrestricted prior on U, as in seedprice.md. The bound depends only on the selected band and the other bands' specified linear shifts at fixed masks and fixed duals. The affine observations and intersections of good events cannot be retained to claim uniformity. The cost of all low R terms before the deterministic energy factor is at most

    2^(12170−21500) + 2^(12170+14660+14−249·170).

Adding the large R estimate proves the stated bound. The argument uses the 43 raw products for cancellation and the original 45-product estimate on the constant mode. Neither requires replacing an observed value in the prover. The remaining task is to bound the contribution of frequencies with d>65536.
