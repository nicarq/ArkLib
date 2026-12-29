# Two more paid bands in the sparse branch

Use the hypotheses and exclusions of sharpen.md, then compact.py and compact(G,h). The further loss is below 2⁻⁶³ conditional on the fixed root proposal. The maximum numbers of unpaid images for h=0, h=1–3, h=4–9 become 5,4,3 respectively. At most 14,13,12 tiles have an unpaid image or an opening, respectively, and at most 2,2,1 tiles have two such planes. No tile has three.

## Band 2 of row 29

Group 13 in this row is the second 256-word group of the L1 consistency quotient, consisting of extension components 2 and 3. Choose the largest support index d of the L1 mask on row 109, necessarily positive. For each of these two components, the upper coefficient at d−1 is the mask coefficient at d times the L1 opening value at lane 127. The other source rows vanish.

The K polynomial for lane 127 is nonconstant except with probability at most (2²⁹/q)³². Indeed column 255 vanishes. In one active T₀ packet take two slots whose last 256-word plane is nontop, possible by their indices 8i+7 mod 11. The last sixteen entries of each determine the corresponding lane values at Boolean vertices. All 32 must vanish for a constant polynomial. In choosing the two slots take i=0 and 2, whose indices 7 and 23 have distinct quotients and both are nontop. As in pivot.md, a nonconstant lane gives a uniform K value outside slope loss 11/q⁴. The chance both components vanish is then q⁻².

Group 13 multiplies big slot 141 in band 2. This slot of X₁[109] vanishes, since A₀ ends at slot 140.375 and the sole possibly nonzero upper B₀ starts at 150. Thus the corresponding setup slot is unused by T₁ and A₁ through T₀. It is also outside the B₁, D₁ and compression observations of pivot.md. Add this whole slot to the admissible variation. For h<4 include band 2 as a possible single repair band if 2≤h. For h≥4 keep the same common pivot test.

## Pivot band of row 8

When h=0 and no native pivot is available among big slots 32–63, group 40 already gives freedom on the good event. Otherwise the first 32 slots may be varied freely through T₀ with exterior B₀ fixed by repairing the pivot. Use the same rank-loss count as sharpen.md with c=184, group 40, as the first binary slot. This gives at most 2⁴³⁵² patterns. Each determines all thirteen binary planes c=172,…,184 by the shortened binary observation of that proof. The two additional low groups c=188,189 both have index ≥32 in the row and hence are known in full. Inverting the odd mask modulo sixteen recovers their entire inputs, which include all upper digits of the first root Y compression. This determines the upper product over the field.

The thirteen prescribed bit planes cost at most (2³²/q)²⁵⁶·2⁻³³²⁸ using the B₀ comparison. Except for an additional q⁻¹²⁸, some bit-plane multiplier cell for that compression has degree at least 64. Otherwise the upper half of each 128-word portion of B₀ vanishes. Conditional on B₀ and T₀, with exterior held, vary that cell's multiplying setup entry and repair the native pivot. Triangularity on the upper product gives at least 64 free field words. The probability of also prescribing the upper product is therefore at most q⁻⁶⁴ on this branch. These are marginal counts before observing the multiplier, as in sharpen.md.
