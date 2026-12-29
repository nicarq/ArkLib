# Seven simultaneous groups for every input

This is a marginal law of the original T₂ images. It requires **no native rank, prefix lift, donor condition, or restriction on the query**. It strengthens the nine individual row estimates of [the second transition](../../carry/next.md). All indices start at zero. The matrix entries and packing are those of [StockSource.lean](../StockSource.lean).

Fix the request before the setup. Take the 90 T₂ products from X₂ rows 12,13 and 16 through 22. Structural zeros mean rows known to vanish identically by the tests below, before observing setup. On arrival at L3 the following conclusions hold.

* Outside one joint exceptional mass below 2⁻¹⁸⁰⁰⁰, in **each of seven groups separately**, all the indicated products other than structural zeros admit domination on nonnegative tests by independent uniform field products. Every group consists of whole eight-column tiles, retaining all the indicated images of a tile in the same comparison. The proof allows all earlier stopping and selection. The comparison does not retain other setup readings or masks selected using setup.
* The joint probability of reaching L3 with the sum of the packed energies from these 90 products at least **3,896,000** is below 2⁻¹⁶¹. The remaining 210 images, response, opening and suffix are outside this bound. This result alone does not give the image comparison for all columns in [the two-average test](separate.md).

## Observations and row laws

Condition on the root search table and the L1 point. Root success depends only on the request and this table. The setup remains uniform. Use the same values of the following readings on all paths, even ones that might fail later. The actual nonnegative expectation on paths arriving at L3 is bounded by the full expectation after discarding those path indicators. None of the expressions below requires replacing the selected L1 or L2 mask by an independent one.

Use a big slot for 2048 words and a cell for 128 words. A band b is the group of 64 big setup slots starting at 64b. The output Y(r,b) is their dot product in the degree-128 ring with the 1024 cells sᵣ of row r of X₂. Each band therefore consists of 1024 independent degree-128 ring elements. The first four bands are exactly the setup prefix P used by T₁.

* The two opening rows r=12,13 are fixed. They consist of L1 openings of X₁ rows 0 through 63, as each expanded opening uses 32 cells. The fixed part of X₁ has 16768 big slots. A zero opening row is structural.
* For r=16 through 22 let zᵣ be the vector of 16384 field readings before digit expansion and packing. It consists of the second half of T₁ at index 4+8(r−16), the next seven entire products and the first half of the following product. These are among products 4 through 60. Their source rows are fixed. Thus zᵣ is a homogeneous linear observation of P. Its rank d is zero or at least 1024. Indeed any nonzero source row has a unit cell in the degree-2048 ring, since the coefficients are short. Its full product is uniform and the shortest used segment has 1024 words. Rank zero means the entire resulting row sᵣ vanishes structurally.

In either degree 2m=128 or 2048 the ring has field factors from Xᵐ±ι with ι²=−1. The orders of q=2³²−99 modulo 4m are m. For a fixed sign, projection of a cell is in the monomial basis of that field. Its entries are a±ιb with integer a,b in [−16,16] for the packed cells. Equality of such entries implies equality of both integers since the sum of the two squared differences is at most 2048<q. This proves the unit assertion for any nonzero cell, also for the shorter X₁ values. It gives the stronger fact that projection of sᵣ to **one sign** determines the whole row. The packed digits determine zᵣ by inverting the pairs over the odd field and recomposing all eight planes. In particular each scalar pivot coordinate on the projected row has at most 33² possible values.

## Group assignment

The tile of Y(r,b) is (30+10r+b) mod 64 by the offset 3312 of the image digits. Assign the tile through any of its raw occurrences r=16,…,22, by

    k = (r−16+⌊b/4⌋) mod 7.

[The checker](grouped.py) verifies all 64 assignments, including collisions, and the following properties. Every tile is assigned, even if its row is structurally zero. The group sizes are 6,8,10,10,10,10,10 tiles. In each group each band has exactly one raw occurrence and at most one of the two opening occurrences. **All four prefix bands use the same raw row 16+k.** This last property is what permits a single rank test on those four bands even if many different zᵣ are equal.

## Prefix products

Fix one group. Its nonzero opening products on b<4 are jointly uniform, by fixed nonzero multipliers in distinct bands. If the raw row is structural we are done on these bands. Otherwise condition on z=z₁₆₊ₖ and the opening products in these bands. The tape P is uniform on this affine leaf. Test whether the four raw products are jointly onto on the remaining directions.

Failure gives a nonzero functional of the outputs pulling back to the span of the fixed readings. Choose a band and sign with nonzero component λ of this functional. By the nondegenerate field trace pairing, restricting the setup changes to this band and sign alone gives λ times the sign projection of s₁₆₊ₖ. After division, this projection is in a fixed scalar space of dimension at most d+128 for this choice of band, sign and λ. Indeed the z map is fixed and only one opening product uses this band. This counting argument is made on the original law of z before conditioning on any of its values or opening outputs.

At most d+128 pivot coordinates determine a vector in this fixed space. Each has at most 33² possible values and together they determine z. Uniformity on the d-dimensional image bounds the failure mass by

    8 q⁶⁴ (33²)^(d+128) q^(−d).

On successful leaves the prefix raw products are fresh uniforms even given the openings. Drop the success indicator only after that comparison and then use the uniform joint opening law.

## Remaining bands

First condition on the entire prefix. On each b≥4 the raw multiplier is now fixed, and the opening multiplier if present was fixed before the setup. The remaining bands are independent. For a nonstructural raw occurrence, a loss of rank on either sign puts the projected raw row in the span of the projected opening row, using the zero space if absent. This includes accidentally zero raw multipliers. There are at most q⁶⁴ choices in the span. By injectivity this costs at most q^(64−d) per sign on the original prefix law. With a structural raw row only the opening reading can remain, and that needs no exception.

First integrate these six bands on the good event, discard their success indicators and apply the preceding prefix calculation. This order matters because the prefix may itself determine all six raw multipliers. Union over the seven groups gives the stated exception using d≥1024. No condition on success of another group's test is used in the distribution of any group.

## Energy

Let Eₖ be the total packed energy of the indicated products of group k. Fill structurally zero positions by independent field words in the upper bound, since energies are nonnegative. After the group comparison take each field word to the full 32-bit grid by the injection into balanced digit strings. For any rate t>0, with G the common good event on arrival,

    E[1_G exp((t/7) Σ Eₖ)] ≤ ∏ₖ E[1_G exp(t Eₖ)]^(1/7)
                            ≤ (ρ M(t))^(1/7).

Here ρ=(2³²/q)^(128·90), and M(t) is the product of the independent digit moments for 720 cells, each with 32 weights one and 96 weights two. The last product uses each of the 90 products exactly once. The exact [arithmetic](grouped.py) at t=.00361 verifies M(t)<exp(3896000t−7·112). The choice of t is in natural units. Exponential Markov and the single rank exception give the claimed tail. No seven-group independence is assumed.
