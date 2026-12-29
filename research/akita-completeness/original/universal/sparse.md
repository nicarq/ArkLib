# Stock zero and sparse coefficients

These are statements about StockSource.lean, StockFold.lean and StockSampler.lean with the coefficient table and query fixed before the setup. The same setup is used throughout. No change to the selected nonce or its checks is made.

## Zero

[Zero.lean](../Zero.lean) proves closure for any tape, points and masks by expanding the original next, including its high terms, binary compression twice and pack. This uses radix at least two. For the all-zero coefficient table the reached state, whenever present, is zero at all levels. The exact conditional admission equals mask availability. Through L3 it is one. At L4, L5 and terminal [the pool argument](../pool.md) proves availability at least 1−2⁻⁷⁹. Theorem `zero_exhaustion` needs no hypothesis for any query or stage. The following stronger numerical bound uses the written estimate for the inner-shell mass.

For h=4,5,6, a 130-bit candidate has probability at least

    p = .7115 binom(128,31) / 2^99

of passing accepted. The low 31 signs are independent and the ranks below the binomial give the complete uniform support law. Indeed colex partitions by largest element j into consecutive intervals [binom(j,k),binom(j+1,k)) of size binom(j,k−1), exactly the recursion in unrank, ending at k=0. Use the inner shell from uniform/uniform.md with its mass .7115. A coordinate of the projected vector differs from its exact scaled value by at most 31 ticks by the table error of at most one tick. Adding another 31 to each component magnitude increases the possible norm by at most 62√2 ticks relative to the exact norm, within the 351 tick margin. The tested half of the odd roots suffices. As the candidate words are independent, the binomial tails for fewer than 8,7,5 in 172,165,151 trials respectively are each less than 2⁻¹⁴⁷ by sparse.py. The masks retained by a successful pool need no distributional analysis at zero. Hence each late exhaustion has probability at most 2^(−147·4096) by independence of attempts at that level, and the total is at most three times this. The [cosine table and filter inclusions](../pool.md) now have Lean proofs. This stronger rate still uses the written .7115 mass estimate. The unconditional [Lean zero-input bound](../Zero.lean) uses the weaker mass estimate and gives 2^(−79·4096) per stage.

## One through four packets

A packet consists of 2048 field coefficients with indices 2048(512b+k)+i for 0≤i<2048, 0≤b<1024 and 0≤k<512. Its five native columns are p=5k,…,5k+4 of row b. The table may be arbitrary there. A single field monomial is one coefficient anywhere in one packet. The stronger single-digit case requires only one nonzero scalar in the native signed digits.

For at most four packets, the root response is bounded by 4·51·64 since rootMask has ℓ₁ norm 51. The 87-bit rank fits in binom(64,31)binom(33,10), and the complementary ordering in rootMask assigns disjoint supports. Thus the first root attempt passes.

Measure big slots in units of 2048 words and ordinary cells in units of 128. X₁ has 110 rows of 256 big slots. Its possible occupied slots are the union over active packets of

    6p+d,                          d=0,…,5
    15360+floor((11b+j)/8),        j=0,…,10
    16768+11b+j,                   j=0,…,10

and the common suffix [28032,28099). These are the decompositions of the response, opening and images followed by all terms of suffix, using the widths in foldParts. The 136832-word suffix occupies only row 109. Each packet contributes at most one slot per local column from each of the first three lists, since each list lies in fewer than 256 consecutive slots. Thus at most 13 physical rows contribute in any column. The entries lie in [−4,3] including the binary entries. Every L1 proposal has absolute response at most 31·13·4=1612 and passes. These arguments use only support and coefficient bounds.

## Stronger L2 bound for one packet

For one packet take d<5 in the first list, since 51·64 fits five balanced radix-eight planes. For a single coefficient take d<3 since the root shifts are distinct and hence the response is bounded by 2·64 per coordinate. For a known zero root opening, the second list can be omitted. Let R and C be the sets of possible rows and local columns of X₁. Then possible X₂ slots, still in units of 2048, are

    3c+l             c in C, 0≤l<3
    768+2r+l         r in R, 0≤l<2
    988+8r+l         r in R, 0≤l<8
    [1868,1909).

Indeed each opening and each image is zero on an empty row and the response is zero in each empty column. The packing operation is contained in each ordinary cell. There are 30 rows of width 64 big slots. layout.cpp takes the union and counts positions by residue mod 64, also pairing residues 32 apart. For arbitrary openings the following are componentwise upper bounds.

    input            |R|   |C|    X₂ rows    X₂ slots   per column   per pair
    single digit       6    84       20          347         10          16
    monomial           6    96       20          383         11          18
    packet             6   106       21          413         12          18

For instance a monomial forces at least ten empty X₂ rows, so at least 800 of the 2400 ordinary T₂ digit cells and 80 of the 240 opening cells feeding X₃ vanish. An assumption that all T₂ outputs are free would lose at least 12800 scalar ranks here.

Condition on the history through X₂. For any one coefficient of the next fresh L2 response, the linear form on the masks has squared norm at most 14336 n with n from the per-column count. This is the packing identity with 32 single and 96 doubled squares of entries bounded by 8, and signed permutation of each contributing cell. By l3/shape.md the prefix support and signs give variance proxy (21/80)·14336 n. Sum the Chernoff bounds at 1912 and 2185, then multiply by 131072. The one-attempt rejection is below 2⁻⁵³, 2⁻⁴⁶, 2⁻⁴⁰ for the three rows respectively (sparse.py). Each exhaustion uses the corresponding 4096th power. The selected mask need not have the unconditioned law.

## A sufficient leaf for L3 without previous rank hypotheses

Expose setup coordinates through a superset of all setup reads needed to compute X₂, and the original mask attempts through the selected L2 proposal and relevant points. The extra setup exposure is for this calculation alone. In the first 640 big slots, the following dirty set suffices for one packet. All indices are big slots, without reducing them modulo the setup length.

* Mark the active p and C for the two image multiplications and the corresponding high terms.
* Mark 11(b mod 128)+j and floor((11b+j)/8) for j=0,…,10 for the root sliced image products and root opening product. The latter is unnecessary when that opening is zero.
* Mark 8(r−u)+j, j=0,…,7 for r in R, where u is the slice start in 0,27,55,82. Mark 2r and 2r+1 for the opening products.
* Mark the first 32 big slots for both compression rounds. The largest such bit list has 2048·32 words.

All addresses at or above 640 can be exposed too. These covers follow by taking the nonzero multiplier support in productRows, using outerProduct's slice start and the ordinary and big slot widths above. They are deterministic given the packet location and query. In the version omitting the opening, its vanishing modulo the field is known from the fixed input and query. Neither reaching the level nor fixing the selected L2 mask imposes any condition on the remaining setup coordinates. The L2 opening reading depends on X₂ and its point only.

The ten bands used by T₂ consist of 64 big slots each. layout.cpp counts at most 194 dirty slots in all, at most 19 in the last six bands together, and at least one fully clean band. For a given image row r and band a, check whether an actual nonzero ordinary cell of X₂[r] corresponds to a clean setup position in a. If yes the image is fully uniform on this leaf. Indeed a nonzero physical cell with entries bounded by 16 is a unit. Modulo either irreducible factor X⁶⁴±ι, ι²=−1, vanishing would imply xᵢ²+xᵢ₊₆₄²=0 mod q for every pair, impossible by size. The factors are irreducible since q≡5 mod 8 has order 64 mod 256 by successive squaring and all roots have order 256. If the test fails the image is already known. Images in distinct bands are independent given this leaf. Each tile in fractional.md uses original indices 10r+a differing by 64, with at most five indices, hence distinct bands.

Consequently each individual tile has a full cover of its remaining variable images after moving every known image to the fixed part of the score. Larger groups can use the distinct-band mixtures in fractional.md. This also works for arbitrary fixed inputs using any such deterministic superset of earlier setup addresses, though it can leave every reading fixed. It does not make Z₂, the opening or the final binary suffix independent of the images by fiat. The first two are known on this leaf and the last uses the deterministic binary upper bound. The unpriced term for nonzero inputs is the joint probability of reaching this leaf and failing its score. Later levels need separate charges. No unconditional nonzero L3 or later exhaustion bound follows solely from counting the dirty addresses.

Run python3 sparse.py and compile layout.cpp using a C++20 compiler with assertions and optimization enabled. The diagnostic opening=0 uses the optional vanishing case. The five labels 0,1,2 mean single digit, monomial and packet.
