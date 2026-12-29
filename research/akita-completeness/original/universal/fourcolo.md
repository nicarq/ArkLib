# Four early independent rows suffice through the full L3 compression

Use [beyond.md](beyond.md) with its weak lift, hypothesis 1 on the sets Hs in [fourcolo.py](fourcolo.py). Use [the four binary reductions](fourbinary.md) for V₃, without hypothesis 3. Replace hypothesis 2 by the following condition.

* On each degree-64 small sign, deleting rows 1,8,14,20 from the first 23 X₂ rows decreases their rank by four. The other nineteen may have arbitrary dependencies.

This suffices for the intrinsic T₂ projection, B₂,D₂,V₂, **all 96 T₃ products**, B₃,D₃ and V₃, at the same joint charge below 2⁻¹⁵⁵. This version does not claim T₄. The 28 sets in the checker have sizes at least 2322. As in beyond.md these are sufficient earlier tests, with no price for failing them.

More generally choose one distinct row index s in [0,23) for each r=6,…,9. Use the same rank drop for the chosen indices. Require each set

    Aᵣ = {j in [272,512) : floor((512r+j−3312)/80) = s}

to have at least 35 entries and the checker to succeed with this tuple. Alternatively omit a row r in 7,…,9 if all X₂ rows indexed by floor((512r+j−3312)/80) for 0≤j<512 are zero. In that case the eight T₃ products at r are structural zeros, with no independent replacements claimed. Enter None for its index and apply the rank-drop test only for the remaining donors. This version still proves both outer pairs and both first reductions. The choices and corresponding Hs tests are made on earlier data, before exposing the 45 late T₁ products as in beyond.md.

## Changes to the rank proof

Use the method of beyond.md for the reserve projection with the new sets. Use eleven of the available Bits and the 80 paired Late positions. The 42 response tests, all low T₂ additions and the B₂ corrections use the same proofs. In particular the intrinsic projection makes all ten products of each specified donor row independent uniform field polynomials jointly with all rows 23 through 29, retaining the actual remaining T₂ products. This follows on each band from the deletion rank condition at both signs. Extend just these independent products to the digit grid after eliminating the L2 reductions. Every selected T₂ product contributes fresh logical letters at its own eight positions in X₃. A dependency involving the other rows cannot reintroduce these digits elsewhere.

For the exterior T₃ additions after the response rows, take r=6,…,11 successively, omitting structural zeros. Each has eight dedicated offsets pivot[r] in the checker, disjoint across rows. The first four rows use the sets Aᵣ, row 10 uses the guaranteed free X₂ row 27, and row 11 the guaranteed free row 29. A chosen letter contributes only at that X₃ position among these products. It is absent from earlier corrections on Q and the preceding pivots. Apply the one-row contraction calculation for seven exterior bands, six contractions and two final cells, a 576-bit surplus per addition. The six J2 addresses all use free products from indices at least 230. Their F2 copies remain frozen during these tests. After adding B₂ as in beyond.md, the twelve addresses I3 are still freely available for B₃.

For the interior T₃ band first use the six response tests. Then add rows 6 through 10 in order, omitting structural zeros. For each use its own Aᵣ positions on [272,512), with s=27 for row 10. The maps on these positions cost 255+128+10·128 scalar constraints for C₀, the second D₂ and earlier interior T₃ rows. None of their multipliers reads the fresh digits of the current row. For a single active small sign even 35 positions give

    4(35·64−255−128−10·128)−2048 ≥ 256.

Both signs improve this. Row 11 vanishes here. Finish its interior projection and both D₃ readings as in beyond.md, using the row-10 opening argument of [partial3.md](partial3.md). Only the first 32 cells of row 10 may fail to be free, so the needed six-dimensional face is still available on every allowed Boolean stratum.

For the two B₃ outputs use the six paired positions in I3. Their common fresh multipliers are the six lower digits of T₃ index 80 from row 10. The one-product lower-plane argument and linked-top price of beyond.md apply with four contractions and two final tests for two simultaneous outputs. All other T₃ values can be retained, including any structural zeros. For each successive projection use the same comparison order and V₂,V₃ argument as beyond.md. The extra separate exterior additions remain within the same allowance for contractions and proposal unions.
