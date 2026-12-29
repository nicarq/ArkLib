# Ten groups with a fixed half-prefix test

The main rank-one result of pairgroups.md on all 150 products in rows 12,13,16,…,28 works in ten groups at joint cost below **2⁻¹⁰¹⁴** under the test below. Use tenpairs.py. Its groups list pairs of tiles as in fewer.md. There is no test on a setup value. A sufficient test on the input and ordinary query alone is given below.

## Rank test

Let T be the native map. In the prefix P of 256 big setup slots, let P₀ be its first 128 and P₁ its last 128. For each early index e=17,…,22 let E be the nine big T₁ product maps of that raw row, padded by zero away from P. These are fixed on knowing the returned root mask. Set i=1 for e=17,21,22 and i=0 otherwise. Require on each big sign

    rank(T,E) − rank((T,E) restricted to the complement of Pᵢ) ≤ 2.

Rank here and below is over that sign field, not the prime field. The test for e can be omitted if its corresponding late row is structural. Those pairings are (17,24),(18,24),(19,25),(21,25),(20,26),(22,26). No test is needed for e=16. The rank difference is exactly the codimension of the allowed changes on Pᵢ after linear correction on all other slots to preserve T,E.

### An input-only test

The rank test is automatic if the native support lies in P. Indeed then Z₀ ends by position 256·6, so for e=17,…,22 at most the single E₀ opening row t=60 survives. There are at most two combined equations including T.

Otherwise T can be restored independently outside P. Any e with at most two possibly nonzero source rows meets the test. One can also check this condition with many possible rows as follows. In the nine fixed source rows mark all possible local positions from the six-digit strings of native-active columns, i.e. columns where a native row is nonzero. Mark the actual nonzero positions in opening row 60 separately if it occurs. This marking requires no root draw.

In the correcting half P₁₋ᵢ find a sequence of source rows, leaving at most two possibly nonzero rows unselected. At each step require in the chosen row a whole six-position string of a native-active column, all of whose local positions are unmarked in the other still unselected rows. For the opening row use one actual nonzero position with the same disjointness. Earlier chosen rows may have marks there. A private string guarantees a nonzero entry on both signs unless Z₀ vanishes altogether. Indeed the native rows are multiples of a common v, and the root response is a single common ring multiple of v. Every active entry of v is a unit, hence a nonzero common multiple makes every active column nonzero. On a root pass the six digits recover the response, and a nonzero short digit slot is a unit. Thus the selected rows give a triangular minor on each sign after choosing a nonzero position from every private string. If Z₀ vanishes only the single opening row can remain. In either case the rank difference is at most two. This is a sufficient pattern test only.

## Restricted count

For a linear kernel of big equations of sign codimensions at most n on one band, the projection to s nonempty active small signs at each of the sixteen cells per big slot has codimension at most 1024sn by the two-sign lemma of suffix.md. The same applies to any big submodule with these codimensions. To see it directly, each big sign has at least 64−n free coordinates. Take the contribution of the first sign on its free positions, then quotient each slot by the one-slot image of that sign and count the contribution of the second sign on its own free positions. The one-slot map has total scalar rank 1024s, giving the assertion. Subsequent restrictions by h known products lose at most 128h additional scalar directions.

By the paired pivot argument of merge.md, when a target segment has conditional scalar rank ≥1024z, the price of a rank failure on this band for these signs is at most

    2^(8192n + 2048s + (8/s)·128h − 32767z).

Indeed the pullback of a nonzero dual on the s signs is in the annihilator of the projected directions. It determines the target digits by projected packing, using ≤8/s bits per affine pivot. The cost q^(64s) for the dual is included. The directions after the known products must be fixed before observing the target segments for this price.

## Low overlaps

On high bands use exactly the integration of fewer.md. It has the same types of pairs. A low group with only one raw row uses pairgroups.md. In the remaining groups the early row e uses bands 0,…,3 and l uses the two bands of Pᵢ only. No other low raw row is present. With a structural row omitted the single-row argument applies. Use the same residual-row rule and subsequent integration if the early row has pₑ=0. The only possible nonzero late row in a pair has positive rank off the earlier negligible events.

Let z be the larger sign rank of the late list modulo the native and early equations. At fixed T and the early list the actual late segments have scalar rank at least 1024z. If z≥1 integrate the two late products jointly first. To test a dual on one band b keep the other band of Pᵢ unchanged. The admissible changes of b have codimension at most two on each sign after correcting through the complement of Pᵢ to preserve T,E. Corrections beyond P may use a single nonzero native position there if one exists, as the native image is then spanned there. Otherwise exterior changes can be zero. Choose linear sections over each sign and impose the nine late readings. They add at most z more ring conditions per sign since T,E were already preserved. Hence n=2+z suffices. The late multipliers are known once all these readings are held, but the correction directions just constructed depend on T and the fixed rows alone.

Charge 128 scalar dimensions each for at most three affected early products, and for the openings 12,13 in affected bands. These product maps are known at the earlier marginal given T,E, before holding the late readings. The number h charged is at most five. In the layout, e=17 has no low openings, and e=18,…,22 have at most two. For e≥18 the possible response digits in these nine source rows all come from columns ≥640. When any is present correct T through such a column, touching no high band in the comparison. When none is present, e can have positive rank only at e=22 through row 60, and that group has no low openings. Even if one high opening is touched then, h≤5. For e=17 allow one high opening without any condition on the location. This fully accounts for products that cannot be dropped until after the low comparisons.

The displayed rank price with n=2+z, h=5 saves at least 1023 bits for either s and every z≥1. After substituting both late products, forget their extra readings and use the ordinary single-row argument for e.

If z=0, the proof of fewer.md on split packets forces, off the same negligible events, no complete active packet in the nine-row interval for l. Indeed the comparison span in that proof has dimension at most ten irrespective of the sign ranks of l. Thus only two partial exterior packets can remain and pₗ≤2. Each nonempty partial packet has at least five positions, so containment in the earlier span also forces pₑ≥4 off the single-packet exceptions. In this case remove e first. Given T and the late list its segments have scalar rank at least 1024(pₑ−2). Both lists together add only pₑ ring equations beyond T per sign as an upper bound. On one band charge at most two further products, one late and one opening. With n=1+pₑ, h=2 and the rank parameter pₑ−2 the same 1023-bit surplus holds. After the substitution and forgetting the early readings use the ordinary single-row result for l.

The order is chosen on T, with rank failure priced on the corresponding earlier marginal. A union over 130 bands of raw products and three patterns plus the single-packet and edge exceptions gives the claimed total. The resulting image Markov premium is 141·10/(512a) at tilt a in place of the 16-group premium, subject to separate pricing of the missing cells. No conditional uniformity is asserted across groups.
