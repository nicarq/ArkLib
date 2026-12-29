# All repeated blocks and all single active blocks

The last-row intrinsic independence of [peer29.md](peer29.md) holds unconditionally outside mass below **2⁻²¹⁰** for either of the following inputs, with arbitrary ordinary query.

* A single nonzero native block, in any one of the 1024 positions.
* One nonzero native block repeated identically in all positions.

There is no restriction on the 2560 big slots in the block, or on their ranks after any setup observation. This statement is about the intrinsic X₂ matrix, not the image of T₂ through earlier setup constraints. See [peer29plus.py](peer29plus.py).

## Less expensive recovery of the missing scalar

Keep all notation and observations of peer29.md. On both families the full V has dimension at most fourteen per big sign. Exclude the stronger event that s restricted to B belongs to the restriction of V to B on either sign. The same pure-containment argument applies since the entire V projection to B has dimension at most fourteen, and each determining B slot costs only 256 bits. Thus the price is at most

    2⁻¹¹³⁶ + 2·2^(14·256)(2/q)²⁵⁶.

In the incidence count record any determining positions for D whose total cost is at most 49408 bits. We explain below why such positions are available. If there is more than one possible scalar t on the affine line in that proof, and the B coordinates are constant throughout the line, then extending the line to t=0 gives a vector in V with the same B coordinates as s. This is excluded. Hence on a nontrivial feasible line some B coordinate varies and has only 2²⁵⁶ allowed values. This replaces the previous 6144-bit charge for recovering t by 256 bits.

The resulting charge for defect at least 1562 is at most 2^(49408+256)/(q¹⁵⁶²−1). The available scalar rank is therefore at least 487. The final two-sign comparison costs at most 2·2^(512·29)/q⁴⁸⁷. These estimates fit the stated budget.

## Repeated blocks

On the interval [32,256), the multipliers of peers 69,77,85,93,101 have period eleven from the common T₀ digits. The multiplier of 61 also has period eleven, since every root opening has the same eleven 256-word digits. No nonzero linear combination of these vectors can be supported on J as a vector, since the interval outside J contains a full period. The remaining seven peers, indices 5 through 53, can thus contribute at most seven dimensions to D. If the native row is nonzero beyond the prefix, no element of D can use it with a nonzero coefficient. Otherwise peers 13 through 53 vanish because the response expansion ends no later than slot 6·256. Thus r≤7 in either case and any determining set costs at most 7·6144.

## Single active block at index i

Again if the native row is nonzero beyond the prefix it cannot contribute. Otherwise the peers 13 through 53 vanish and r≤4. With the native row removed, at most seven early response peers, one opening peer 61 and one active raw peer from 69,…,101 can occur. The last assertion follows from the eleven-slot support of the sole native digit packet. Hence r≤9 and r≤8 already suffices by arbitrary determining positions.

If r=9 all nine peers must themselves be supported on J on the given sign, including the active raw peer and the opening peer. The eleven slots of the one active T₀ packet are all nonzero except on mass at most 11·(5·8⁹/q)²⁵⁶. Indeed use the three consecutive nontop planes on one 256-word chunk of [initial.md](initial.md) and require their low bits to vanish, counting before fixing the other digits. A nonzero slot is nonzero on both signs by shortness.

The opening peer can meet J only if the eleven width-256 chunks starting at chunk 11i meet [2048+8·128,2048+8·195). The eleven raw slots starting at 16768+11i must either be contained in J translated to their peer row, or meet the boundary of that peer row. The boundary case cannot meet J in that row. Combining these conditions leaves only i=280,…,284 and the raw peer 77. Its local start is 11i−2944.

* For i=280 use position 141 of that raw peer, and for i=281 use position 147. Each lies in the packet. The corresponding slot of s is **zero**. These whole slots lie within the upper B₀ digits, outside its only possibly active slice number two.
* For i=282,283,284 the packet meets B. Choose any meeting position. The corresponding s slot costs only 256 bits.

In either case the selected coordinate is nonzero on at least one vector of D, namely the raw peer. Extend it to a determining set by eight arbitrary further positions. This costs at most 8·6144+256=49408 bits. The chosen positions depend only on earlier data at T and not on Y. The incidence argument above now applies in full.
