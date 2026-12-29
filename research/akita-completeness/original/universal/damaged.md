# A weaker exterior test and some globally deficient native matrices

Keep the statement and group partition of [together.md](together.md), including the common discarded mass below 2⁻¹⁷³. The following tests may replace its weak root lift. They depend only on the native table, ordinary query and returned root proposal. The statement remains conditional on these tests. Run [damaged.py](damaged.py) alongside the earlier checks.

Write T=T₀, A for the upper formal product with Z₀ and D for the formal D₀ map at the root. Use big setup slots. Write P for projection onto [0,640), L for the subspace supported on [1408,2560), and V for ker P ∩ ker D. The ring has the two sign fields of [suffix.md](suffix.md). In [StockSource.lean](../StockSource.lean) and [StockFold.lean](../StockFold.lean), D uses 11264 slots of width 256, ending at big slot 1408. Thus D can act on [640,1408), and vanishes on L.

## Tests

Choose a set E of exceptional native blocks, possibly empty. On im T require a product of the full space on blocks outside E with an arbitrary linear image on E. Equivalently the nonexceptional blocks are jointly free at fixed exceptional values. This is a test of the linear map before any observations.

* Require T(V)=im T and (T,A)(V)=(T,A)(ker D).
* In each sign let e be the rank loss of T on L relative to the whole tape, using the larger loss across signs. For a block i in E delete the 11 big slots [11(i mod 128),11(i mod 128)+11) from [640,1408). If the surviving set has n slots require n−e≥384.
* In X₁ each native image block i occupies exactly the big slots [16768+11i,16768+11(i+1)). The first three blocks may belong to E. For any other block in E require every X₁ row it meets to belong to
  {71,…,76} ∪ {78,…,95} ∪ {98,…,108}.
  At most six of these rows may be touched, at most four in 98 through 108, and each touched row may meet at most two exceptional blocks. A crossing block counts at both rows.

For E empty one can therefore lose 384 sign dimensions on the tail. For the maximum of 15 exceptional blocks one can still lose 219. Every original weak lift satisfies the tests with E empty since L lies in V. The improvement is strict. For example take ordinary point zero and native unit columns at 1280+b for b=0,…,1023 in the respective blocks b, zero elsewhere. These entries arise from coefficients 128^j at the constant position of the corresponding five-column group, with j the column's index within that group. The first five columns vanish so D=0. Both T and A use exterior slots only, but T loses 128 coordinates in each sign on L. One may also delete the unit columns of blocks 0,1,2 to obtain globally deficient examples. The claims for these examples concern passing proposals.

## Replacing the exterior correction

The uniform linear law and T(V)=im T make (P,D) jointly independent of T. At fixed T the values on E may be redundant, and A can be correlated with all these readings. At fixed T,A,D, any changes of P preserving D on their support can be corrected through V by the second equality. This suffices without independence from A.

On the n surviving slots first require the T change to vanish modulo T(L), at a cost of at most e big-ring equations. Indeed the two sign quotients are linear spaces of dimension at most e over the respective fields. Pad their rows to the same number and combine by CRT. Choose an arbitrary linear lift in L correcting T. Impose D on the original increments and A on the corrected increments, for at most 511+2047 scalar equations. These direction maps are fixed independently of T's observed values. Neither D nor B₀ sees the lift in L.

A nonzero eight-tuple of formal B₀ duals of concatenated Hankel rank r has one-slot transpose rank 8r. On these directions the [two-sign estimate](suffix.md) gives rank at least

    8(n−e)r − 2558 ≥ 3072r − 2558.

The multipliers on the surviving slots use only nonexceptional T digits, since each of the eight slices uses 128 consecutive blocks. The full independent grid in these blocks costs less than two. Two bits per pivot and the [joint count](../rank/tile.md) give failure below 2⁻⁷³⁷. The failure test is on the original T marginal before imposing any value of A. Thus on good leaves B₀ is freely correctable at fixed P,T,A,D. One may replace B₀ by independent uniforms for the subsequent failure estimates. For a prefix change preserving D first correct T,A through V, then restore B₀ by this test. The resulting changes outside the prefix meet none of the ten T₂ bands. The rest of the earlier arguments use only these correction and marginal properties.

## Exceptional blocks in the later tests

In every digit count first fix the exceptional block readings. The other T blocks are still jointly uniform. Under the independent B₀ substitution, (P,D,B₀) is independent of all T blocks. Continue to avoid or list the actual first quotient exactly as before. No argument conditions on a rank test to infer fresh digits.

* In [complete.md](complete.md) intersect each non-anchor window with the complement of the exceptional slots in its own X₁ row. Row 65 loses at most [141,161), retaining 91 positions. Each touched interior row loses at most 22 positions. The one-sign dimension before preliminary scalar costs stays at least 26 as in that proof. The windows at 66 and 109 are intact. All new grid comparisons on the 45 T₁ products now follow unchanged. This includes the comparison used in pricing the last two B₁ tests.
* In [group29.md](group29.md) and [row29.md](row29.md) the D₁ substitution need use only the clean openings among rows 66 through 108. Their setup positions consist of at least 74 big slots, two per row. The split-half estimate of [terminal/raw.md](../terminal/raw.md) continues on this subset with the same exceptional mass. The earlier 65 ring constraints and 1533 scalar equations now give rank at least 72r−⌊1533r/256⌋ at r<128 and 72r−1533 otherwise, by chunk shortening and the two-sign estimate respectively. Four bits per pivot leave a cost below 2⁻²⁰⁰ including the constant grid factors after the split-half exception. The six donors of each actual group-29 test and row 109 are all intact. Only this D₁ premise of row29.md is needed here, not its separate 108-anchor test.
* For opening row 14 in [response.md](response.md) use the ≥24 intact rows in 66 through 95. The same listing argument costs below 2⁻⁵⁸⁰⁰. For the row-15 rank test in together.md use the intact openings in 96 through 108 on the corresponding subset of the first 416 cells. There are at least 18 big slots there. The split-half estimate holds on these intact rows and the rank bound with 14 ring constraints leaves at least 6164 bits after counting the duals.
* For high response rows choose a clean row among the options in together.md. If opening 14 is present, either row 96 or 97 is available or more than four options remain among 98 through 108. For the low responses replace 96 through 102 by any seven intact rows of 96 through 108. Where row 15 occurs use seven intact rows in 66 through 95. The entropy proof fixes neighboring letters even across row boundaries. Every digit group meeting a selected slot belongs to a nonexceptional block.
* In the low Y test delete any exceptional slots of the row being tested, at most 22 for an interior row. Use c≥161 for row 65. The checker finds a surplus above 20000 bits. The subsequent joint low late test uses the resulting free Y values. The early raw product tests continue to use the original uniform prefix at fixed T.

These changes leave all mask-selection and candidate-substitution steps in their original order. The root price 2⁻⁷³⁷ fits both the 2⁻¹⁸² earlier comparison and the direct group budget. In the latter use 2⁻⁵⁸⁰⁰ for opening 14. The 2⁻²⁰⁰ D₁ term replaces a smaller term in the low row-29 comparison and its sum still fits the same 2⁻¹⁷⁵ allowance. The structural zero tests on rows 12,13,16,…,22 are unchanged.
