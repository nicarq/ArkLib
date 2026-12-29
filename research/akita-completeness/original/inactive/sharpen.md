# Removing pivot charges by counting actual low faces

On the branch of pivot.md use sharpen.py, function sharper(G,h), instead of cases(G,h). At further conditional fresh cost below 2⁻⁶⁵ all images of rows 0 through 5 and 7 can use the individual uniform comparison except possibly row 4 when the only raw packet feeding it is g=1022. For h=0 at most six products remain unpaid and at most 14,2 tiles have at least 1,2 unpaid planes including openings. For h>0 the previous counts hold with no triple tile even for h=6.

## Restricting the affine leaf to one band

Fix the root proposal and an independent prospective L1 mask. Consider the sole band h still in question for one of the indicated rows. If h>0 vary all its slots, and if h=0 vary all slots from 32 onwards in this band and the first fourteen cells of slots 2 through 31. Observe all other setup and T₀. As in pivot.md this determines the multiplier. If the product loses rank, a nonzero functional λ of its 128 coefficients pulls back on the varied slots to a functional through T₀, represented by a single big functional V since the two active native rows are proportional.

On every varied 128-word cell, λ applied after multiplication by its X₂ cell determines that short cell from the resulting functional. Indeed the difference of distinct packed cells is a unit by shortness on both signs. Thus fixing λ and V fixes every varied multiplier cell. At a varied big slot k with some active varied multiplier cell the native coefficient must be a unit, since a zero native coefficient would force the functional of that cell to vanish. If all sixteen cells are varied, fixing λ and the multiplier of that slot determines V. When only fourteen are varied, at most q²⁵⁶ possible V remain by invertibility of multiplication by the native coefficient. These are counts of possible multiplier patterns, not conditional probability estimates through T₀.

## Raw slots

Each X₁ slot c gives the low group k=3c mod 64 in row b=floor(3c/64). The whole group determines the raw slot because packing is injective and the stride mask is invertible mod 16. The small input alphabet lifts uniquely. Use the good event from pivot.md giving a nonzero cell among the first fourteen. Two cases suffice by direct enumeration.

* Two slots of the same native packet feed this row with k≥2, one having k≥32. Choose the latter first. Allow 2⁴⁰⁹⁶ choices of λ and 8²⁰⁴⁸ for the first raw slot, determining V. Fill the last two cells of the other group at cost at most 16²⁵⁶ by choosing the unpacked digits. This costs 11264 bits.
* Four slots of the same packet feed the row with k≥2. Use the same first-slot count, allow q²⁵⁶ choices for V and fill the last two cells in each other group. This costs at most 21504 bits.

Before any other setup observation the packet is one uniform T₀. Each prescribed slot fixes eight consecutive 256-word planes, at most one top plane. For s disjoint slots in this packet the atom is at most (2³²/q)²⁰⁴⁸·2^(−5888s) by universal/marginal.md. Thus the smaller saving is 512 bits before density. Use at most six such tests, choosing the packet and slots deterministically.

## The eighteen binary slots of row 7

Use c=153,…,170, one 256-bit plane each at offset 1280 in its slot. For a fixed L1 mask, any two such binary slots with equal first fourteen output cells have a difference whose mod-two convolution vanishes outside the final sixteen coefficients of each stride lane. Any nonzero lane difference is one of fewer than 2¹⁶ polynomials, all supported at indices 80–95. The mask loss of pivot.md is ≤2⁻⁸² per polynomial. Thus after a single 2⁻⁶⁶ exclusion the first fourteen cells determine each binary slot. The same mask and lane positions apply throughout.

Take c=170 first. Its k=62 is fully varied. Allow 4096 bits for λ and 256 for the first slot. This determines V and hence by the preceding injectivity all eighteen binary planes. By the B₀ comparison already used in pivot.md the probability of prescribing them is at most (2³²/q)²⁵⁶·2^(−18·256). The saving is 256 bits before density. The three costs are checked in sharpen.py.
