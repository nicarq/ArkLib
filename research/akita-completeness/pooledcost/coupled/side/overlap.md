# Pairing the low-side comparison with marked channels

Assume a nonzero root. Keep the law and notation of [the joint calculation](../README.md) and [conditional.md](conditional.md). Average the actual low pair energies over all 512 columns and use one prospective set of L2 masks. An unrestricted bound under the earlier written low-digit comparisons is

$$
\mathbb E_{\rm raw}\left[1_{R_2}\,\frac{1}{512}\sum_j L_j\right]<19766,
\qquad
\mathbb E_{\rm reached}\left[1_{R_2}\,\frac{1}{512}\sum_j L_j\right]<19831 .
$$

Both bounds allow further nonnegative restrictions bounded by one on the left. The deterministic maximum for this average is 28672. A bound on the average alone does not give a tail estimate for the maximum or the tariff-weighted price.

## Geometry before the setup

Group the 1024 physical channels into 64 groups of 16, with group index floor(channel/16). Group g and g+32 are the two sides of the same 16 low columns. Pairing preserves the coordinate modulo 16. Column order follows by multiplying the channel by 3 modulo 512, a bijection on the 512 pairs.

The chosen F0 sides form a set F of exactly 32 groups, one per pair of groups. All non-edge choices use the slots 153 through 183. The edge uses slot 152 if the chosen b is 0 or 1, and 184 otherwise. In the all-eight case the chosen b is always at least two. Thus F comprises 3c modulo 64 for 32 consecutive c starting at 152 or 153.

A mark from an active T0 image i contributes the eleven groups (33i+3u) mod 64 for 0≤u<11. This follows from its S1 positions 16768+11i+u, then multiplying the slot by 48. A live T1 row r≤108 contributes the eight groups (28+8r+v) mod 64 for 0≤v<8. This follows from its S2 positions starting at 15808+128r. Row 108 is included in full, for the reason below.

Use d distinct residues modulo four of the live rows, with one representative per residue. This paragraph concerns d≥1, without adjoining any artificial residue. The accepted `PooledCost.LowWindows.count` applied to one active T0 run and those windows gives at least g=max(11+5d,8d) distinct paired groups with a mark. In particular at least g physical groups are marked. A new count gives at least n=3d−1 marked groups **outside F**, on distinct pairs. In fact, the T1 windows alone supply them. Every window has at least three groups outside F except the window r=0 modulo eight, which has at least two. These chosen windows remain disjoint after pairing by `PooledCost.LowWindows.distinct`. The accepted `PooledCost.OppositeWindow.excluded`, `sizes`, `project` and `count` prove this via the inverse multiplier 43 modulo 64. This yields at least 32, 80, 128, 176 actual columns respectively for d=1,2,3,4, each with a chosen F0 side and a marked **other** side.

When all eight slices are active and d=1, there are two opposite T1 windows. For the first seven slices take the starting S1 row floor((16768+11i)/256) for any one active root image i in each slice. All these starts are at most 108, and no residue modulo eight is available in all seven slices, as checked in `overlap.py`. Thus both possible residues modulo eight with the common residue modulo four occur. These two windows occupy both sides of eight paired groups. The T0 run has at most three groups in those paired groups by `PooledCost.LowWindows.overlap`. Hence use at least 24 marked physical groups and eight outside F in this case.

## Integrating the marks

Fix the raw L0 coins first. Except for raw mass at most 2⁻¹²⁸, any L0 pass has a nonzero Z0 slot in rows 0 through 59. This is the one-occupied-column argument in `pooledcost/activation.md`. One nonzero short multiplier determines at most one unfiltered mask of a contributing row, after fixing the other masks. Consequently d≥1 except on the stated mass.

Use the first moment of equation (1) in `lowcost/low_charge.md` with the selection factor omitted, as there for the raw version. The reference mean per side is 4816. `lowcost/tailsingle.py` gives error(1,1)=26 for one T0-fed L1 slot and error(1,−1)=1 for a live T1 half. These are second norms of conditional mean errors, so the absolute first-moment errors on the raw submeasure are bounded by the same numbers. The T0 test requires only one active slot, allowing all remaining contributions. Use the T1 comparison in preference to T0 on overlapping marks. This choice is fixed before setup, and the two marginal proofs work separately.

The earlier low-charge selection list stops at S2 position 29696. To include the upper half of row 108, use its own half comparison in `shifts/argument.md`, section From a live half to a partial-opening charge. That section includes all 218 halves and explicitly locates this one in block 29. The selected L2 scalar uses just one cell in this block, independently masked across blocks. In the proof of equation (1), discard all other block factors by modulus at most one, then apply the 1024-word comparison to the chosen half. The same proof and constants apply since neither the location of the block nor any other part of its suffix enters this one-channel calculation. Charge the union of the prior raw T1 rank exceptions by 218·2⁻²⁸⁹ before applying the final selection factor. This extension and the imported physical first-moment comparisons are written steps.

Before any replacement budget the [F0 mean](conditional.md) for one side and 14336 for the other. With one through seven active slices take f=6906 and a single edge-group correction l=7737−6906. With eight active slices take f=7148 and l=0. Replacing any chosen-side estimate by its mark saves at least f−4842. A mark outside F saves 14336−4842 instead. Every T1 mark saves an additional 25. Count at least w=8d T1 groups, or w=16 in the special all-eight, d=1 case. The raw average before rare events is therefore bounded by

$$
14336+f+\frac{l-g(f-4842)-n(14336-f)-25w}{32}.
$$

Here g and n are the physical group bounds, with (g,n)=(24,8) in the special case. The largest value over all eight cases is 632491/32. Add 28672 times the two exceptional masses, then apply 1.003291 to pass to reached mass. This gives the opening bounds. `python3 -B overlap.py` verifies the group geometry, the constants from the earlier script and the arithmetic.
