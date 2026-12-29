# A full high-band projection for a raw row

Assume [outerbands.md](outerbands.md)'s weak or damaged lift. In addition to its 126 products, all six high products of X₂ row 18 can be made jointly uniform through every remaining product, keeping all X₂, the first 256 big slots, the L2 selection, opening and response. The joint price is below 2⁻¹⁷⁴ under the following sufficient test, on the fixed F rows alone. This supplies both absent tiles of [lastpair.md](lastpair.md) through the whole complement.

Choose t in 20,…,28. On the full prefix of 256 big slots take the 1024 scalar words of F[t]'s T₁ output in a half used by row 18. Take the second half at 20 and the first half at 28. At each X₂ row u=16,…,22 other than 18, take only the same half of the output at t+8(u−18). Require the target words to increase scalar rank over these six vectors by at least **640**. An easier sufficient condition is an increase on either big sign of the full F[t] through the six full peers. Indeed one free sign projects bijectively to either half. This latter test always passes for some t if the two big sign ranks of F sum to **115** or more. Otherwise each t=20,…,27 gives a dependence on each sign in a disjoint set of seven rows, costing at least eight dimensions of the 65 on each sign.

To price failure, first use the original prefix law as in [grouped.md](grouped.md), before selection and before any other observations. Hold the six peer halves, the root search table and L1 point. The selected 64 ordinary cells in each peer row are now determined, as are the same positions in the two fixed opening rows 12 and 13. The corresponding target cells determine the target half by unpacking and recomposition. Conditional on these peers any such array thus costs at most q⁻⁶⁴⁰.

On actual high-band directions vary just these 64 ordinary cells of the setup in one high band. Keep the eight peer and opening products and formal D₀, and correct all other required root readings beyond the ten bands. No low product changes. Failure for the target would give a nonzero scalar functional on its output pulling back into a space of dimension at most

    8·128+511=1535.

For the count, use this test on the indicated cells before making any exterior corrections. Its span depends only on the eight known arrays and fixed data. For a fixed functional, restrict the pullback to one active ordinary sign. By perfect field multiplication pairing this specifies the corresponding target sign array in a fixed scalar subspace of dimension at most 1535. Each determining scalar coordinate in the monomial basis takes at most 33² values. Such a projected array determines the whole target array by shortness as in grouped.md. The price over all six high bands is at most

    6 q¹²⁸ (33²)¹⁵³⁵ q⁻⁶⁴⁰ < 2⁻⁸⁹⁰.

The exterior correction is already accounted for by outerbands.md. Add its 126 directions through all nine raw and opening rows to the present projection through the eight other rows. This proves the assertion without conditioning the pricing estimate on successful correction.

The same argument permits any number of the seven raw rows, adding each through the unselected raw rows and previously added ones. Replace 20 by 4+8(r−16) and use the same translated indices for the peers. A row needs only one successful test against its actual predecessors. For example all seven pass if both sign ranks are 65. See [full18.py](full18.py).
