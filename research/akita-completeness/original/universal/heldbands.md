# Holding earlier products through one image per band

Use the unmodified [fresh law](outputlaw.md) and the rows, setup bands and two ring factorizations of [grouped](grouped.md). Fix any input and query, any passing root proposal and the fresh L1 point before averaging over setup. No condition on the native matrix is required.

For each b from 0 to 9 choose at most one raw X₂ row in 16,…,22 and at most one opening row in 12,13. The choices can differ by band. Choose any two or fewer fixed big T₁ readings at indices t<65, collected as F. Use structural zeros as in grouped. Outside one common loss below 2⁻¹⁴⁹⁰, each such list separately admits the following upper comparison on nonnegative tests.

* Keep the actual joint law of F and the chosen opening-row products on the four prefix bands.
* Give all nonstructural raw products and all nonzero opening-row products on the six exterior bands independent uniform field grids, independent of the preceding joint law. Here an opening-row product is called nonzero when its fixed multiplier is nonzero.
* Keep zero products at zero.

In particular every chosen nonstructural **raw** product on a prefix band is also given an independent uniform grid. The comparison keeps F through these products. It permits different raw rows on different prefix bands, unlike the previous common-row test. Opening-row products on those four bands need not be independent of F. On dropping F those opening products have their own joint uniform law on the nonzero rows.

The common loss means there is a submeasure below the actual setup law of this mass deficit. Acceptance indicators can restrict it, and should be discarded on nonnegative tests before invoking its comparisons. No observation from another list is automatically retained. This removes the simultaneous raw-row assignment and pair-retention conditions in the [weighted comparison](coupled.md). The actual residual-energy tail there remains open.

## Prefix law

Write q=2³²−99. Let P denote the first 256 setup slots of 2048 words. The scalar base field has q elements. On either sign X¹⁰²⁴=±ι the big ring projects to a field of degree 1024, and on X⁶⁴=±ι the small ring projects to a field of degree 64. Here ι²=−1. Identify scalar dual arrays using the usual coordinate dot product in both rings. The adjoint of multiplication by C is multiplication by C(X⁻¹), since the negacyclic shift is orthogonal. This involution interchanges the two signs. Thus pullbacks of full big readings span big submodules. At a nonzero small dual component its multiplier's corresponding sign projection is recovered by inverting this involution and dividing by the known component.

Take any nonempty subset J of the chosen nonstructural prefix raw products. Let Z collect their entire visible source readings zᵣ, before radix-16 decomposition and packing. One row consists of the second half of a big T₁ reading, seven whole readings and the first half of the next. Their multipliers are fixed. Write d for the scalar rank of Z on P. Each selected row by itself has rank at least 1024, since a nonzero fixed short multiplier contains a unit cell. Hence d≥1024. Any fixed tuple of packed source arrays costs q⁻ᵈ on this original P marginal.

Condition on Z, F and the chosen prefix opening outputs. These are linear observations with known coefficients. On their affine leaf the raw products on J are affine functions of P. We bound the probability that a dual relation in their direction space has a nonzero functional on **every** product in J. Equivalently some such tuple of scalar output functionals pulls back into the span of the fixed observation equations. The raw products use distinct bands, so on each selected band its pullback uses exactly one of the packed rows.

For a fixed two-sign functional on one band, recovering both signs of the packed row recovers all logical digits by linear inversion. An affine family of pullbacks of scalar dimension w thus allows at most 2^(4w) rows by choosing determining logical scalar positions. For a pure functional use the [one-sign inverse](repeatfive.md) on the packed row. Its logical projected entries have the form x±ιy with both digits in [−8,7]. Each permits at most 256 values and determines both digits since 2·15²<q. Thus a w-dimensional affine family permits at most 2^(8w) rows. On any combination of bands the same counts apply to tuples of rows when using one of these two forms.

### Visible rank 1024 through 1791

Restrict the relation to one selected band. Only its own fixed opening output costs any rank there. For a two-sign functional, at most q¹²⁸ choices, the dimension is at most d+4096+128, counting two full fixed equations on both big signs. Use the one-row probability q⁻¹⁰²⁴.

For a pure functional there are at most 2q⁶⁴ choices. Before imposing the opening let W be the span of F and Z restricted to this band. On each big sign, the projection of the F span has big rank at most two. The projection of W is also a big space. Indeed the scalar duals of either a whole or a half product span a full sign field on projection. For a half this follows because a polynomial of degree below 1024 maps injectively and the second half differs by a nonzero scalar.

A big space of rank m on one sign, intersected with the requirement of a prescribed pure small sign on every cell, has scalar dimension at most 512m. In fact each big position projects to its first eight small cells plus or minus ι times the next eight. They are still pure on the prescribed small sign. Each of m determining big positions therefore allows at most 8·64 dimensions. This also bounds fibers by applying the assertion to differences.

If W on each big sign adds zero rank over F, W is contained in the full F span, since that span is a big submodule. The intersection has dimension at most 2048. Otherwise choose a big sign on which W adds rank t≥1. Its projection after the pure requirement costs at most 512(2+t). In the kernel of that projection, modulo the opposite fixed F space, at most d−1024t scalar dimensions remain. Indeed the scalar space W modulo F has dimension at most d and its map to the chosen sign modulo the projected F is onto a space of dimension 1024t. Within the opposite fixed F space the pure restriction costs at most 1024. The total is at most

    512(2+t) + d−1024t + 1024 ≤ d+2048−512.

With the opening constraint one may have an arbitrary dual on its output. The extra unrestricted opening space has dimension at most 128, so this intersection can grow by at most 128.


The full-support probability at d<1792 is at most

    q⁻¹⁰²⁴ (q¹²⁸ 2^[4(d+4096+128)] + 2q⁶⁴ 2^[8(d+2048−512+128)]) < 2⁻¹⁵³⁴.

### Visible rank at least 1792

Enlarge the Z equations by including each whole product that supplies any of these words. The resulting big submodule has scalar dimension at most 2d. In fact its sign projections agree with those of Z, each of dimension at most d. Include F, and write D≤2d+4096 for the scalar dimension. The fixed opening equations add at most 512.

Use all of J and fix its dual tuple, with at most q⁵¹² choices. Proceed as in [the mixed-sign count](multiscan.md). Project the enlarged big space to the bands where both small signs occur, giving dimension K. With openings this becomes K+s for 0≤s≤512. There are at most 2^[4(K+s)] pullbacks from the possible packed rows there. In a fiber the remaining big kernel has dimension D−K, and at most 512−s scalar dimensions can be added by openings. Intersecting with the required pure small signs on remaining bands leaves dimension at most (D−K)/2+512−s. Indeed use determining big positions as above. Different positions can use different pure signs because each is wholly contained in one band.

The tuples of packed source rows therefore number at most

    2^[4(K+s)+8((D−K)/2+512−s)] ≤ 2^[8d+4·4096+8·512].

Since each determines Z, the full-support failure costs at most

    q^(512−d) 2^[8d+4·4096+8·512] < 2⁻⁶⁰⁰⁰.

Only the original uniform marginal on P enters either probability count.

## Eliminating the random order

On a successful leaf at J, the annihilator of the direction image is contained in the union of the |J| subspaces where one output component is zero. It is contained in one such subspace, since q>|J| and each proper subspace would have relative size at most 1/q. Thus one actual output axis is free. The leaf law includes a full independent uniform on that coordinate, which can depend on the leaf.

Write Pᵢ for replacement by an independent uniform at index i and μⱼ for the joint law of the subset J with F and the chosen prefix openings. The signed measure

    ∏_{i∈J}(1−Pᵢ) μⱼ

vanishes on every successful conditional distribution. Its ℓ¹ norm on the average is at most 2^|J| 2⁻¹⁵³⁴ by contraction. For the full list expand the identity using Pᵢ+(1−Pᵢ) at each index. The all-P term is the desired product with the original joint marginal of F and openings. Every other term uses just the bound for its own subset with independent uniforms in complementary coordinates. Their total ℓ¹ norm is at most 3⁴ 2⁻¹⁵³⁴. This argument never fixes an order of the free coordinates.

## Exterior bands and a common submeasure

On b≥4 first condition on all of P. The [exterior test](grouped.md) gives the independent uniform product law for each chosen pair of nonstructural raw and nonzero opening multipliers, except at cost at most 2q^(64−1024) per choice on the P marginal. This includes accidentally zero raw rows. Different exterior bands use independent setup coordinates. Drop the exterior test indicators after averaging these products first. F and the prefix opening law can be retained.

For each prefix list trim the pointwise excess of its actual joint distribution over the desired one, lifting the trim proportionally to the original P fibers. Take the common minimum of all such densities on P and restrict further to the exterior tests. Each resulting marginal has the required domination.

There are at most 1+65+65² fixed reading selections, 8⁴ prefix raw selections, and 3⁴ prefix opening selections. The exterior exclusions use at most 6·7·3 choices. Their combined price is below 2⁻¹⁴⁹⁰. The [checker](heldbands.py) verifies this, the rank margins and the source layout after the checks of [grouped](grouped.md). It does not mechanize the conditional linear algebra.
