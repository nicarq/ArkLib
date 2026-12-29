# Paired responses and short periodic inputs

Use the unmodified experiment of StockFold.lean, StockSource.lean and StockSampler.lean. As in phase10.md assume the 1024 native blocks repeat with period P in {1,2,4}, and the first P have full row rank over each big CRT field on the **entire** setup. The condition at P=1 holds for any one repeated nonzero native block. Fix any ordinary query. The following are separate marginal comparisons, on a common reached submeasure outside mass less than 2⁻¹⁵⁸. No lift hypothesis is needed.

* For each r in {0,1,2,6,7,8} take the ten T₂ products of X₂ row r together with the ten products of r+3. At P=4 only, split the pair (6,9) into two individual comparisons. Each list admits domination by independent uniform products, at factor 1.000000002.
* At P=2,4 each of rows 14 and 15 admits its own comparison of all ten T₂ products. Also the two products of row 29 in bands 8 and 9 have one joint comparison. These three comparisons have factor one. For P=1 one can instead use mixedphase.md and high42.md at the prices there, separately from the first bullet.
* At P=2,4 the last 1024 scalar words of T₁[108] and **all** of T₁[109] jointly have an independent uniform comparison. This factor is one and the exception for this statement alone is below 2⁻²⁰⁴⁵.

Here and below a comparison means an upper bound for nonnegative functions of just the named products. No claim of independence between lists is used. Run pairphase.py for the finite checks.

## Native observations

Condition on any returned root proposal. Use the notation of repeated.md. Write D=2048, q=2³²−99, η=2³²/q, t for the P native readings, uniform in P big rings, and d for the L=11P consecutive big slots of their balanced radix-eight digit stream. In X₁ at position c of a full row b=66,…,108 this is d indexed by 256b+c−16768 modulo L. Use the same formula for b=65,c≥128 and b=109,c<128. Write W for the sums of the big setup slots by residue modulo L in [0,1408). Both root outer multipliers repeat with this period in big slots, since the B₀ slices each contain 128 native products and the D₀ multiplier repeats every 11P small chunks. The eight formal B₀ products agree. At fixed t the W observation preserves both outer products. Write A for the 2047 upper coordinates of the root response product, a fixed linear map, and G for the formal 255-coordinate product on the negative bits of the B₀ reductions. Its matrix depends on the common B₀ reduction y only. At fixed W,t, preserving the first four big slots and G fixes both layers of compression, as in mixedphase.md. Thus W,t,A and the first 32 slots also suffice to retain all of X₁.

We will use uniformity of the common formal B₀ product on its 511 coordinates conditional on t, outside prior mass below 2⁻¹⁶⁵. In the proof of high68.md use L big slots of distinct residues in [256,1408). Preserve only t. Against a functional with width-256 Hankel rank r, the scalar rank in d of its pullback to these directions is at least

    R=80Pr              for r<128,
    R=88Pr−2048P        for r≥128.

Indeed for the first use the chunk shortening lemma of complete.md on the kernel of dimension at least 88P·256−2048P. The second follows directly by codimension. In each chunk choose the same r spanning digit columns before restricting to this kernel. Thus at most 8Pr selected columns are top digits, and the same holds after pivoting on the restricted equations. Count by first assigning nonpivots. A scalar word with n lower pivots and a top pivot costs ≥3n+2 bits against the full 32-bit grid. With n≥1 lower pivots only, its cost is ≥3n−log₂(5/4)≥8n/3. This gives ≥floor((8R−16Pr)/3) bits. Pay η^(PD) and at most 4q^(2r−1) projective functionals at each r by rank/tile.md. Uniformity then follows by linear projection on each good t fiber. This is a prior price. It does not condition on W or A.

We repeatedly use the two-sign count of strip15.md. Before extra scalar restrictions, the annihilator for a list of big module equations of scalar rank p is itself a big submodule. Its intersection with the dual of s active small signs has scalar dimension at most sp/2. Choose determining big positions on each big sign, ≤p/1024 in total. Each such position combines its first eight small cells with the next eight by a scalar ±ι, ι²=−1, preserving the small sign condition, leaving ≤512s coordinates. Extra scalar equations add at most their number by quotienting. On a tested product the component of a functional on each active small sign is equivalent by perfect pairing to multiplication by a nonzero element of that field.

## Pairing the response rows

Use the prospective L1 comparison of carry/argument.md at factor 1.000000002. The good mask proof of rowphase.md works on each of the P length-eleven cycles. For the 44 rows contributing to c<128, or those contributing to c≥128, translation by 256 generates each cycle. The mask sum operator is invertible at every nonconstant Fourier mode over each big sign except on prospective probability at most 40·2⁻⁶⁴⁵. In detail the eleventh roots have degree five, five consecutive powers are independent, and fixing the other masks specifies five short masks of individual atom 2⁻¹²⁹ if the operator vanishes. The same multipliers work for every residue cycle.

Write the X₂ response in local big slots. For chosen c put j=3c−64r. Vary slots j,j+1,j+2 on one setup band. These are aligned with the partner column c+64 on row r+3. Restore W by a fixed module section on [640,1408), impose t and the e extra equations in this table.

    r      c                                    e      u
    0..2   first ten full columns of the row    0      0
    6      [140,149)                            2047   2304
    7      [153,163)                            0      0
    8      [172,182)                            255    0

For r=6 impose A and note j≥32, so the partner's compression is also retained. For r=8 impose G, with j≥4. No other pair needs these extra equations. Indeed in X₁[109] the quotient ends at 140+3/8, upper B₀ ends at 151+3/8, negative B₀ bits run from 152+3/4 to 184+3/4 and after 195 this row is zero. Each pair's **whole** X₂ multipliers are fixed, not just the tested triples. At P=4 and r=6 one may retain both multipliers but test each row separately.

For a nonzero tuple of product duals on the tested band let s count the active small signs of their union. If the tuple vanishes on these directions then the total pullback on the triples belongs to a space of dimension ≤1024Ps+e by the two-sign count. Identify it by the perfect pairing and recompose each triple with weights 1,16,256. This recovers, on passage, the corresponding fixed combination of the packed raw L1 responses modulo q projected to the active signs. The same dimension bound still applies.

The formal map from d to these projected combined responses on the selected c is onto for the good masks. To see this, on each cycle keep only the nonconstant modes. At each mode the vector of raw outputs from the 44 rows is arbitrary by mask invertibility. Both columns are in the same half, and the 44-row value of c+64 at that mode equals the value of c times a nontrivial eleventh root ξ since 64 is divisible by P but not by eleven. Pack and project this arbitrary vector of D coordinates to the sixteen small cells. On each active small sign the pair combines the two packed contributions by a multiplier α+ξβ, where α,β are in the degree-64 field and are not both zero. This multiplier is invertible, since ξ has degree five over that field. Equivalently one may first extend the base by the degree-five field of roots. Both big and small sign fields remain fields on scalar extension. Thus every nonconstant mode is free after the combination. Fourier inversion supplies all zero-sum tuples on the cycle, and the selected positions have distinct indices there and omit at least one index. Descent gives surjectivity. For a single tested row take one of α,β zero.

For the prior price fix the formal B₀ value, using its earlier conditional uniform comparison at t. In particular the G restriction matrix is fixed. All terms outside the 44 rows at the chosen columns are now fixed except for 768 A₀ digits in the first r=6 slot, listed at u=2304 bits. The partner columns of r≥6 are ≥195. For each list, with n selected columns, the combined responses impose at least

    k=1024s(n−P)−e

scalar equations on d. Their prior cost is bounded by η^(PD) times 2 raised to the negative of max(2k,3k−PD−1), by the word pivot count above or the crude count of the 11PD−k remaining digits. Use (3−s)q^(128s) tuple choices, replacing 128 by 64 in separate tests. Sum over the bands, lists, tests and mask exceptions. This gives less than 2⁻⁶³⁰ in addition to the common B₀ cost. Uniform comparison follows by affine counting on the kernel leaves retaining the two rows. The common outer reading and root compression stay fixed on those leaves whenever needed. L1 passage was used for the digit recomposition before discarding its indicator.

## Extending the opening atom when P=2 or 4

Use rows 14 and 15 separately as in mixedphase.md. For the opening source at local slots 4 through 25 take eleven successive X₁ rows starting at 66 or 98. They have all eleven distinct starting phases. The 32 ordinary cells per opening determine its 128 extension-field values by unpacking and recomposition. Put Q=q⁴. Split the eight high axes into the log₂ P lowest axes and the remaining axes, reflecting c=Pz+r. In the latter axes the weighting convolution on z modulo eleven is invertible, as every factor (1−x)+xY^(2ⁱ) is nonzero at every eleventh root of unity. The field of size Q contains no nontrivial such root. Thus at each of 128 lanes the openings determine all eleven evaluations on disjoint groups of 16P digits, with the same 4+log₂ P low axes. The shift −16768 and every 256b are multiples of P. This proves the claimed grouping even across native-product boundaries.

Let n=4+log₂ P, and take h=12 for P=2 and h=16 for P=4. Except with probability at most

    (2·15⁴/Q)² + 2(15⁸/Q)² + 4(15ʰ/Q)^(n−3),

each evaluation determines h digits given all its other letters. Indeed first find an injective triple of the original four axes by the disjoint pairs and one fresh axis of repeatH.md. For each of the four possible triples, at fixed injective triple the n−3 remaining independent axes each permit an extension attempt. Use the eight digits on the first face and any h−8 of the corresponding eight digits on the second. A nonzero difference on those h positions gives at least one nonzero evaluation on the triple, so the resulting affine function of the new axis is not identically zero. Its chance of vanishing is ≤1/Q. Sum over the 15ʰ possible differences and use independence of the different extension attempts **given just the triple**, without choosing it by inspecting the other axes. The unused axes have some nonzero face weight. Thus on a good point the atom of any prescribed eleven openings is at most

    8^(11·128·(16P−h)) / q^(2048P) < 2^(−a),    a=11·128·3h−2048P−1.

This is a count prior to any observation correlated with t.

## Mixed projections

Use exactly the directions of mixedphase.md. For row 14 preserve t, and vary just the 22 opening slots. For row 15 let F consist of T₁[0:5], all fixed linear products given the root mask. On the unrestricted setup write d₀=rank F and p=rank(t,F). Both are multiples of 1024, with d₀ either zero or at least 2048. Preserve t,F,W,A and the first four slots and G while varying the opening slots and/or the raw slots 32 through 63. Restore W outside all bands as before. With only the raw slots one may omit G as the entire prefix of 32 slots stays fixed. These observations retain all multipliers of each tested row. No projection of an L1 response or a selected mask is needed.

For a fixed failing dual with s active signs the list of possible arrays on the chosen sources has size ≤2^(4p+8e/s), replacing p by 2048P in row 14. Here e is the scalar charge beyond the big module equations, 0 in row 14, 2047 for the raw-only row 15 test and 2302 for every other row 15 test. Indeed use the two-sign count above and the invertible raw-pair transform of mixedphase.md, with at most 256 choices at each projected sign coordinate and sixteen per ordinary coordinate when using both signs. At fixed y the direction constraints and thus these lists are independent of t,F.

For row 14 take the opening atom. For row 15 use the strongest of three prior prices.

* For openings alone use the same atom with the common B₀ conditional comparison. There is no union over y, since this test does not prescribe the values of F, only the selected openings. The extra restriction on setup directions that preserves F is fixed before t.
* The raw array determines the last 1024 words of F[0], F[1:4] and the first 1024 words of F[4]. By the pure-sign half argument of strip15.md their joint rank is at least d₀/2. Thus use q^(−d₀/2).
* For both arrays at once condition on t for the raw part. The rank of the raw segment falls by at most d₀+2048P−p, by intersecting the span of the raw readings with the span of t. Use 2^(−a) q^(−d₀/2+d₀+2048P−p) and allow q²⁵⁶ choices of y. No conditioning on y is used in this third price.

The worst sign in the last three counts is s=1 since e≥2047. The row 14 test is cheaper than the d₀=0 opening-only test even for s=2. The script checks all possible ranks. Including the point and dual choices the cost is less than 2⁻¹⁵⁹ in addition to the earlier B₀ allowance.

## The last raw product when P=2 or 4

Hold t,W,A and the first 32 slots. Then all X₁ multipliers are fixed. Vary setup in [32,128) by a section giving arbitrary sums V of the increments by residue modulo L there, and restore W using [256,1408). These corrections do not affect T₁. Impose t,A on the directions. For the last 1024 words of T₁[108] and all of T₁[109], a failing functional active on s big signs gives a pullback on V of the two phase multipliers of d separated by 256 positions. On each active sign, as a linear map in d this has rank ≥10P over that sign field. Indeed on each eleven-cycle the two shifts give a polynomial α+βY after indexing by the step 256. This polynomial is nonzero and can vanish at at most one of the eleven roots. The t equations cost at most 1024Ps scalar coordinates on the active signs and A costs another 2047. Thus at least k=9P·1024s−2047 scalar equations are imposed on d. As all constraint matrices are independent of t, pay at most 2^(2048P+1−3k) for fixed dual. A dual on just one sign has no component on T₁[108], since its component would be supported on only half the product. Thus use ≤2q¹⁰²⁴ choices for s=1 and q³⁰⁷² for s=2. On good fibers the entire named tuple is uniform. This does not hold the rest of T₁.

Finally retain t,W,A and the first 256 setup slots instead. These fix X₁ and all T₁. With the L1 point and proposal tables this also fixes X₂[29], including its suffix. Indeed by Stock.one and Stock.foldParts the two outer products at L1 require at most 1792 and 1760 chunks of 256 words respectively, within the retained prefix. The first 192 ordinary cells of this row are precisely the packed digits of the raw tuple just proved uniform. On either chosen band vary those first 12 big slots only, with W corrections outside all ten bands. Impose t and A. By the two-sign count a failed dual imposes ≥1024s(12−P)−2047 linear equations in those digits, with at most (3−s)q^(64s) duals. Pay four bits per pivot at density η³⁰⁷² using the earlier raw comparison. The resulting directions are independent between bands and every tested multiplier is fixed on them. This gives the last T₂ comparison. These two final tests together cost below 2⁻²⁰⁴⁵.
