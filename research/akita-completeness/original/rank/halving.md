# One exterior projection before the L2 proposal suffices

This is the rank application for T₃ bands 2–7 in exterior_local.md. Use the fixed family, actual proposal laws and comparisons of fullrank.md and wide.md, and the earlier terms charged there. The only additional assumption is an explicit projection condition at S₂. The test uses T₁, but does not use a selected L2 mask, an L2 response or any later data. The new joint charge on its successful paths is <2⁻¹⁷⁶, besides the earlier exceptional costs.

Define big slots as in wide.md. Let R be the fixed set of seven slots in wide.md. In each of six bands a=2,…,7 of width 32 big slots put

    W={1,5,15,17,19,23}.

Also put C={1,5,6,12,15,16,17,23,27,33,37,44,47,48,49,55,59}, now local to each of the three width-64 bands a=1,2,3. The following sufficient condition is particularly simple. On [64,254) remove R, all singletons, all copies of W and all copies of C. On the 120 remaining big slots Q, require that the following be jointly onto.

* The 26 non-singleton fixed T₁ products plus all 45 variable T₁ products, the upper product for z₁, formal D₁ and the four formal B₁ outputs.
* All 90 products of T₂ bands 1,2,3.

No rank in the later degrees is presumed. Root corrections and the higher six T₂ bands use the already proved corrections of fullrank.md. As always, this is a test of increments at the fixed multipliers. This section has not proved its probability.

## Scalar reduction lemma

Let a possible dual relation on some outputs belong to a scalar subspace K. At a new set of setup directions the relation must obey

    Dv + M(x) πv = 0,     v ∈ K,

where D is fixed, π picks the block of functionals for one row, and M(x) applies transpose multiplication by the same fresh packed cell x in each of six ordinary rings. Distinct possibilities x,y have M(x)−M(y) invertible. Indeed a difference of the uncompressed planes is short and nonzero, and the argument of fullrank.md for the paired packing proves nonvanishing on each CRT field. Write Kₓ for the surviving subspace and H=K∩ker D∩ker π. For x≠y, the two Kₓ intersect exactly in H. Thus at most one x gives

    dim π Kₓ = dim Kₓ − dim H > dim K − dim Kₓ.

This costs at most one atom. In a cycle testing each row once, the losses telescope. On the complement of these atom events the loss in the cycle is at least the sum of the dimensions of the projections of the final subspace, hence at least its dimension. Each cycle halves the candidate dimension. This is valid for any initial subspace supported on a subset of rows. One may retain the unneeded steps of a cycle, since each contributes a nonnegative loss.

## The six response products in each of the six bands

Use the explicit list Z of 45 ordinary offsets from globalsetup.py. At j∈Z choose the six ordinary setup cells at j, varying their 768 scalars freely. Corrections supported on Q preserve all previous readings through T₂. All other W slots, all C slots outside this chosen set of six cells and R are fixed. The existence of these directions follows from the assumed test. During this step the rank being established does not involve any T₂ values.

For a fixed L2 proposal vary one T₁ packed raw donor cell of S₂ in each of the input columns now specified. At step i, offset j=Z[i], use b in assigned(i) of the checker and c=(512b+j)/3. This is the low position of an aligned response triple on row b. The first 36 offsets have one b each, cycling through six rows six times. The last nine have both b≡j mod 3 and b+3, taking the smaller b in 0,…,2 in that description. The checker verifies all alignments. For every c, a complete donor in S₂ row 18 or 19 can be used so that its only formal B₁ multiplier is at a big slot below 64. Use the first such donor. Its only other appearance in a previous setup multiplier is in the T₂ products at ordinary offset c in each band, hence in C. These cells are independent on the full T₁ digit comparison.

No varied cell affects the system on Q, so choose the corrections by a fixed linear right inverse there. On the actual success event such an inverse exists. After replacing the grid and discarding indicators the test can be defined arbitrarily by a fixed linear rule where that inverse does not exist. In each direction already tested and the one currently being tested, no as-yet-unexposed input cell is used in a T₂ multiplier. Indeed c mod 512 is never among preceding or current offsets. The right side to be corrected is therefore fixed before exposing the current pivot. The L2 response digits influenced by this cell occur only in W at j,j+1,j+2, with no preceding tested offset among them. These facts are enumerated in halving.py. They permit choosing the earlier tests without dependence on later pivot variables. Every input pair (donor,c) is distinct. Thus the next test has exactly the form of the scalar reduction lemma. On a passing proposal the low plane can be computed as the balanced residue modulo 16 of the integer response. As in forward.md its largest atom is at most 2⁻³²⁰. Use those residues as the defined test even off the passing event. No passage probability is used.

Classify a nonzero candidate by its active row pairs {0,3},{1,4},{2,5}. For each nonempty set of h pairs apply the cycle bound to the space supported in that set, of dimension 1536h. The six cycles leave at most 24h dimensions except for 36 single-atom events per set. For each remaining fixed candidate with exactly these active pairs, the last nine tests include three fresh tests for each pair. Freeze the unused donor in a pair at that test. The equation has at most one solution for the donor with a nonzero corresponding functional. Conditioning in the stated order therefore costs at most 2^(−960h). There are at most q^(24h) candidates after six cycles. A union over the seven sets and 4096 prospective tuples gives the first term of the checker, before density. No earlier failure cost is multiplied by this union.

## The fresh rows

Holding all ordinary offsets Y and L of halving.py fixed now leaves full rank on the six response rows. Indeed every direction used above leaves those cells fixed. On the full T₂ comparison, first fix the bits. The positions Y are the 33 remaining offsets at or above 240 in W, and L consists of 16 through 23. For each j in Y vary the outputs of five rows 6 through 10 at this position by exposing their five fresh T₂ raw cells. For the test directions vary the six setup cells freely, correcting the earlier outputs, including the six response rows, without changing any other Y or L cells. No such corrections need any T₂ values. This step makes no use of the response proposal test or its chosen right inverses, only the resulting rank. The raw T₂ lists in these rows are disjoint. Row 6 uses an opening also, but it is fixed before T₂. On the auxiliary grid each tested packed cell has atom 2⁻⁵¹².

Use the first 25 Y offsets for five cycles on the five rows. At each step freeze the four fresh cells not used for the halving test. This leaves at most 120 dimensions. For each fixed nonzero candidate remaining use every one of the eight further Y offsets, choosing one row with a nonzero functional. Their conditional price is at most 2^(−8·512). The L list has been left free. Add row 11 similarly on L. None of the earlier row multipliers sees these row-11 digits after the binary substitution. Seven halving steps on this single row leave dimension at most six. One further atom suffices. The lifts in this step preserve all previous products and can be chosen without inspecting the eight unexposed cells.

In applying these comparisons first remove any later indicators, use the full T₂ and binary comparison to charge the two raw tests and only then price the response rank test on the earlier T₁ comparison. The earlier hypotheses enter by implication without conditioning on their success. halving.py includes the factor two density on each extra charge. Consequently the required 72 products of exterior_local.md are jointly free with [0,64) and R fixed in big units. That condition implies the required freezes of F and J. The added exceptional cost is below 2⁻¹⁷⁶.
