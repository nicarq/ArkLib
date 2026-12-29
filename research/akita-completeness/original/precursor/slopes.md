# Only one outer direction per sign can need a test

**Which hypothesis does this eliminate?** For every request, the fifth estimate can drop both individual outer ranks and all coupled outer rank tests except at most one preassigned combination per field factor. The same calculation removes the V₃ rank test on each support with enough projected dimensions, without a shape assumption on those directions. It does not eliminate the D₃ test, the possible exceptional outer combination or the remaining small projections for V₃.

Use the original [successive fibers](../images.md) and [Stock.suffix](../StockFold.lean). Keep the earlier conditions of [separate4](separate4.md) or [columns5](columns5.md), F₃, full joint rank of the two reduced D₃ opening products after T₃, d₄=0 and the same admission conditions. Replace the two outer ranks and V₃ by only the low-dimension tests specified below. The total additional absolute charge is below 2⁻¹⁵⁷. This fits the fifth-field budget even with the .948 price. The tests concern directions only and omit no measurements from the affine fibers. The proof is written, with [integer checks](slopes.py).

## Incidence bound

Let x have n scalar coordinates over a finite field, in an order such that every coordinate conditional on its predecessors has maximum atom at most 1/b. Consider any list of equations A(y)x=0 with matrix entries homogeneous linear in k+1 scalar parameters y. For 2k≤r≤n the probability that a nonzero y exists with rank A(y) at least r satisfying these equations is at most

    binom(r,k) b^(−(r−k)).

The same proof works for a restricted list of allowed parameter values. The rank is in the x variables. The probability is for the whole existential event.

Work over the algebraic closure for dimension and degree. Choose r linear combinations of the equations whose coefficient matrix has rank r at every allowed finite-field projective parameter with rank at least r. Each such parameter excludes a proper closed condition and the list is finite. If there are none the assertion is immediate. The r new equations are a relaxation. Restrict parameters in projective k-space to the nonempty open set Ω where these r equations have rank r. Homogenize x by adding an unused coordinate. Over Ω the incidence in projective n-space times Ω is a projective bundle of fiber dimension n−r, by solving with a nonsingular minor on each chart. It is irreducible of dimension n+k−r.

Let Y be the closure of its image in projective x-space and e its dimension. The general fiber over Y has dimension δ=n+k−r−e. More explicitly, at fixed x the equations in y are linear and the fiber is the intersection of their projective kernel with Ω. On an open dense part of Y these kernels have fixed dimension and meet Ω. Indeed the maximal-rank locus is open and on each of its charts the condition that a defining minor for Ω does not vanish identically on the kernel is open. The image is dense. This also gives the dimension formula by local trivialization on the kernel charts. In particular 0≤δ≤k.

Take e general hyperplanes in x. They cut Y in deg Y distinct points in this open part. This is the usual geometric description of [degree by a general linear section](https://people.math.harvard.edu/~landesman/assets/harris-undergrad-algebraic-geometry-notes.pdf#page=139). Over the algebraic closure one may avoid the singular locus and the discarded lower-dimensional set. A general complementary plane is transverse at the remaining smooth points by counting planes through each point that meet its tangent directions. No separability of an unrelated projection is required. For these finitely many x take δ general hyperplanes in y. Each kernel is then cut in one point of Ω. These are isolated solutions of the r equations on the sliced product, since they are isolated on its open set over Ω.

The sliced product is projective space of dimension r+δ−k times projective space of dimension k−δ. Under the Segre embedding the r equations are hyperplanes. The product has degree binom(r,k−δ), from the leading term of the product of the two Hilbert polynomials as in [the Segre degree calculation](https://people.math.harvard.edu/~landesman/assets/harris-undergrad-algebraic-geometry-notes.pdf#page=143). Excess components outside Ω cause no problem. At each hyperplane retain components contained in it, cut each other component properly, and count the reduced components of the cut. Their sum of degrees is at most the old degree. For an integral component this follows by the exact sequence for multiplication by a nonzero linear form on its homogeneous coordinate ring, taking the first difference of the Hilbert polynomial and ignoring multiplicities. A nonempty proper hyperplane cut is pure of codimension one. Hence even counting only isolated final points gives

    deg Y ≤ binom(r,k−δ) ≤ binom(r,k).

Finally an irreducible projective variety of dimension e and degree d in projective n-space has probability at most d b^(−(n−e)) on this ordered grid in the affine chart. Induct on n. Ignore varieties at infinity. If the next coordinate is constant on the variety, pay 1/b and remove that coordinate by a linear identification. Otherwise each value gives a proper hyperplane section of dimension e−1 and sum of degrees at most d. Apply induction to its components on the actual conditional grid and average over the next value. Reducible sets use a union bound. Since e≤n+k−r this proves the claim even for supports that depend on earlier sampled digits.

## Outer products

Use p=2³²−99 and the degree-128 negacyclic algebra R with two field factors Rⱼ of dimension 64, as in [grouped](../universal/grouped.md). On a reached leaf just before T₃ let K be the setup directions preserving T₃ and D₃ within the current fiber. The D₃ multipliers use the opening of X₃, already determined by that state and the L3 point. Thus K is fixed before T₃. Number the two outer products by a=0,1. For xᵢ the 672 unpacked T₃ digit cells they act on U∈K by

    Hₐ(U) = Σᵢ U_{672a+i} xᵢ.

For each sign j and projective pair s=[a:b] over Rⱼ put

    Wⱼ,s(U) = (a Uᵢ,ⱼ + b U_{672+i,ⱼ})_{0≤i<672},
    mⱼ,s = rank Wⱼ,s on K.

All ranks are over the prime field. Representatives can be normalized by taking the first nonzero entry to be one. On d₄=0 at most one slope per sign can have mⱼ,s<645. In fact any two distinct slopes give the whole projection of K to the first 1344 setup cells on that sign. Its dimension is at least 40·64 by the 40 outputs of T₄ in bands 0 through 4 on the later directions, a subset of K. These maps at their actual multipliers factor through the indicated projection, since their input intervals lie in [0,1280). This uses only R-linearity on the ambient space. If the dimension test fails the joint event is empty. Neither coordinate slope can be exceptional, by the same argument with 16 outputs on [0,512) or [768,1280).

Choose the exceptional slope on each sign if present. For it put Gⱼ=a H₀,ⱼ+b H₁,ⱼ. Use only the following tests on K.

* For an exceptional slope with mⱼ,s<136 require that Gⱼ is onto Rⱼ.
* If both exceptional slopes exist and the joint rank of their two W maps is below 380, require the two G maps to be jointly onto.

The second test includes the first when both apply. The slopes and the decision of which tests to keep are determined before observing T₃.

To prove sufficiency, any failure of the joint outer rank gives a nonzero functional on R². Pair coefficients in each field with a fixed nonzero prime functional applied to the product. This is nondegenerate. On each active sign the two coefficients determine a slope s and a nonzero common scalar. Asking that the functional vanish on (H₀,H₁)(K) gives bilinear equations in the functional and x, one per basis vector of K. At a fixed functional the rank in x is the joint rank of the indicated W maps. This follows from nondegeneracy on each sign and the invertible change to the two field coordinates of x.

On F₃ use [the T₃ grid](../terminal/l5.md) at density (2³²/p)^(96·128). Expose the six 32-way low digits of every word before its four-way top. For all functionals at once use k=255, r=645, b=4. Thus except at the incidence price all active slopes must be exceptional. For two exceptional slopes the functional now uses only two field scalars. Apply k=127, r=380, b=4. For a single exceptional slope restrict x to its sign in the monomial basis. The coordinates are pairs of the form u±ιv with ι²=−1. Projection is injective on these short pairs since a collision would give two squared differences summing to zero modulo p, with sum smaller than p. The paired coordinates have conditional atoms at most 1/16 in low-before-top order. Use k=63, r=136, b=16 for each sign separately. Smaller ranks are precisely the cases covered by the retained tests.

## First compression products

After T₃ and before reading the reduced outer and D₃ answers, let L⊆K also preserve both outer products. It is known then. For each support J of one sign or both let v(J) denote the dimension of the projection of L to those signs of setup cells [0,64). The first compression outputs in [Stock.compression](../StockFold.lean) act by

    U ↦ (Σᵢ Uᵢ fᵢ, Σᵢ Uᵢ gᵢ),   0≤i<64,

with f,g the two negative bit lists of 256 field words each. Require absence of a nonzero annihilating functional of exact support J only when the projection dimension is below 380 for a single sign or below 1356 for both. Thus if all three dimension thresholds hold no V₃ test remains.

After the preceding joint rank has been obtained the 512 field words are uniform. Negation permutes the field, so use the independent bit grid at density (2³²/p)^512. For a fixed functional on the output pair, the rank of its vanishing equations in f,g equals the indicated projection dimension. On each active sign at least one of the two multipliers is nonzero and the two lists are separate variables. For one sign the paired binary alphabet projects injectively, giving b=4, k=127 and r=380. For both use b=2, k=255 and r=1356. The support-specific union bounds use no condition on a later observation.

## Accounting

Each of the seven incidence charges excluding density is below 2⁻¹⁶⁰. The sum with densities is below 2⁻¹⁵⁷. Integrate each at its own original pre-reading leaf, discarding later restrictions in the upper bound and using only the already established full preceding ranks. The outer estimate uses d₄=0 only to deduce dimension inequalities on the pre-T₃ directions. Outside these charges the retained conditions recover full B₃ and V₃. The original fifth-stage estimate then applies on their intersection, without altering first passage and without multiplying these exceptional masses by an L4 selection cost.
