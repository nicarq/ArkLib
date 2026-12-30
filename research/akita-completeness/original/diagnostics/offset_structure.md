# Paying jointly for earlier structure and L3 offsets

Use L = 1{P(W)>T} m on the exact prior of [(70)](window_gram.md).
Let A be the leaves removed by [(71)](offset_tile.md) and its
zero-cost tests. The following tests define another set F, with
all choices subject to the observation order below. For every fixed
request, including arbitrary native and residual image ranks,

    E[L 1_F] ≤ 2⁻¹⁵⁰,
    E L ≤ 2⁻¹⁴⁹ + E[L 1_{outside A∪F}].                       (72)

Consequently the remaining sufficient estimate is

    E[L 1_{outside A∪F}] < 2031 / 2¹⁴⁹.                       (73)

The 2⁻¹⁴⁹ allowance includes both tests. Neither
uses the 2⁻¹⁴⁵ already charged in (69). The residual keeps the
coverage event, q₀, the graph requirement and the exact minimum
directed count. Payments apply before first-passing selection on the
original Tape × Points × Attempt 0 × Attempt 1 × Attempt 2. No step
renormalizes on passing histories or changes the retained law.

## Which rank is measured

Write Xᵣ for the 128 by 1024 integer matrix of packed cells in
mask row r of X₂. At a group of positions take D to select that
group and sum four consecutive positions, sliding by one with no
wrap. Use [the nine groups](joint_masks.md) cut at 64,192,…,960.
For a group of length n, D has k = n−3 independent columns,
by the leading coefficient of each sum. Here k is 61 or
125. The observed matrix W on that group is

    W = ∑ᵣ C(Mᵣ) Xᵣ D,

where C is the matrix of signed negacyclic multiplication by one
[original mask](../StockSource.lean). Ranks of these matrices are
over the rationals. They concern variation across physical positions.
The rank of the image readings over the setup field is a different
quantity. The calculations below work even when that rank is zero.
If an eligibility condition fails, omit the corresponding test.
All unpaid histories still appear in (73).

Each difference C(M)−C(M′) for distinct decoded masks has rank 128.
Indeed X¹²⁸+1 is irreducible over the rationals by translation and
Eisenstein at two. The integer mask difference is nonzero of degree
below 128. The decoded law has 2¹²⁹ equiprobable words by the 98
colex bits and 31 signs. Work before L₂ passage. Keep or discard
pass flags only by domination of nonnegative charges.

## One fresh word and 43 bits from the offsets

In each group choose at most one row r before the L₂ masks using
the earlier observations through X₂. Fix the other 29 masks. Choose
a 128 by k matrix Z using these observations and the other masks.
Use the following simultaneous test, with t = 59 for k = 125 or
t = 30 for k = 61.

* The earlier rank of Xᵣ D exceeds 2t.
* The rank of W−Z is at most t.
* The signed test (71) holds with 43 replacing 168, using the actual
  proposal before exposing the remaining T₂ images.

The first two conditions alone hold for at most one value of Mᵣ.
Two such values would give a difference of rank at most 2t, whereas
the difference equals an invertible left multiple of Xᵣ D. Thus
their mass is at most 2⁻¹²⁹. Require these conditions to be constant
on the affine leaves used for the last test, choosing the exposure
through X₂ before observing Mᵣ. The proposal itself is now fixed in
the leaf calculation. The signed estimate bounds the conditional cost
on qualifying leaves by 512·511 · 1.001 · 2⁻⁴³. Integrate this against
the first two indicators at their true mass. This proves a cost of
at most 512·511 · 1.001 · 2⁻¹⁷² per group. No independence between
earlier structure, opening, response and image ranks is used.

One may also remove the **entire low input rank exception** for one
designated raw row per group if its product is eligible for the
[whole product comparison](../universal/marginal.md). Choose that
product after the passing root word and points, before the tape. In
this variant even the 43-bit condition is unnecessary when the
designated row has rank at most 2t. Its price is given below.
Structural zeros and products with only 128-wise comparison do not
qualify for this exception. The observed high rank test itself has
no eligibility assumption.

## Two correlated sources and no image test

In each group select at most one eligible pair of T₁ products before
the tape using [the two-source conditions](joint_sources.md). Their
mask rows are distinct. For k = 125 take r = 57 and for k = 61 take
r = 29. Remove the event

    rank(W−Z) ≤ r

for any of at most 2⁸⁰ prescribed templates Z per group. These can
depend on all earlier data, including the true offsets, and every
other mask, provided the two specified mask words are still fresh.
This test does not need a signed image estimate. The zero template
alone covers any arrangement with at most r distinct full X₂
columns in this group, for every mask. Such a matrix of responses
has at most r distinct columns before taking sums.

Here are the details of the prior charge. The [late pair proof](../universal/dualpair.md)
bounds the exceptional probability for **one** predetermined eligible
pair by

    2(256·2⁻¹⁸⁷ + 2⁻²⁰⁴⁷⁹ + 2·2⁻⁴⁷⁰⁰ + 2⁻⁵¹¹) + 4·2⁻²⁸⁶⁷⁰ < 2⁻¹⁷⁷.

The [mixed pair bound](../universal/orbits.md#input-only-conditions-any-native-rank)
is smaller. Two fixed early multipliers independent on both signs
have no such exception. This saves the union over unused pairs.
The pair chosen before setup cannot be optimized after seeing X₂.
On the good submeasure their marginal is dominated by independent
full radix grids with density below 1.001. This comparison is used
only **after** canceling the template and the other 28 rows.

Indeed for a given template let p be the conditional probability of
the rank event over the two fresh masks, put equal to zero off the
good earlier submeasure. Use two independent copies of this pair at
the same earlier data. The diagonal probability in E p² is exactly
2⁻²⁵⁸ E p. Off the diagonal at least one mask difference is nonzero.
If both copies satisfy the event, then

    rank(ΔC₁ X₁' D + ΔC₂ X₂' D) ≤ 2r,

where the primes denote the two chosen packed rows of X₂. This
condition only involves those two raw products and the fixed mask
differences. In particular, even templates chosen from other tape
readings have disappeared. Drop the other restrictions and apply the
marginal grid comparison to this nonnegative indicator. No assumption
of uniformity after conditioning on the other inputs is needed.

### Rank estimate on the grid

Hold the second grid fixed, numbering the rows so ΔC₁ is invertible.
Keep the first three logical cells of the first grid fixed. In the
remaining 128k independent logical letters the matrix of differences
is an invertible affine map over the rationals. This follows from
the triangular window recursion, invertibility of ΔC₁ and the 32
singles and 48 determinant-two pairs of Stock.pack. The grid can be
used here because the whole T₁ product is compared jointly. Digits
at different positions can come from different planes of one word.

To bound rank at most s, fix a subset of s output indices.
Scan window outputs in increasing order. Each new output is a known vector plus an invertible transform of a fresh
128-letter cell. At each of the k−s indices outside the selected
subset, require the new column to lie in the span of **earlier**
selected columns. This span has dimension ≤ s. For the union, take
the subset of successive rank increases on each realization and pad
to size s. Every matrix of rank ≤ s passes some such scan. Given
all preceding cells, membership allows at most 16ˢ choices by
projecting the inverse affine subspace onto coordinate pivots.
This gives the following bound, including the grid density.

    J(k,s) = 1.001 binom(k,s) 16^(−(128−s)(k−s)).

For the one-row exception take ΔC₁ equal to the identity with no
second row. J(k,2t) < 2⁻²⁴² in both sizes. Include the common
marginal exception below 2⁻³²⁰ once. For two rows J(k,2r) < 2⁻⁵⁶⁴.
Since (E p)² ≤ E p², it follows that E p ≤ 2⁻²⁵⁸ + 2⁻²⁸².
Union over the templates **after** this calculation. The exceptional
earlier mass was already charged once per group.

## A deterministic option for arbitrary earlier rows

In addition, on the full 1021 windows, choose b ≥ 2 rows based on
the earlier data alone. Stack their Xᵣ D vertically. If the rank
exceeds 128(b−1)+2r, remove the event rank(W−Z) ≤ r for at most
2^(129b−178) templates chosen before those b masks. Any difference of
distinct tuples has a block matrix of rank 128, hence kernel dimension
128(b−1). Composing with the stack loses at most that many dimensions.
Thus each template accepts at most one tuple, with total probability
at most 2⁻¹⁷⁸. Use one choice of rows and r before those masks.
No raw product comparison or earlier rank exception is required.
When the rank test is inconclusive, leave this cost in the residual.

## Budget and checks

Take F to be the union of the tests above, including the designated
low input rank exceptions. The sum of the costs divided by 512·511
is at most

    9(2⁻¹⁷⁷ + 2⁸⁰(2⁻²⁵⁸ + 2⁻²⁸²))
      + 9(2⁻²⁴² + 1.001 · 2⁻¹⁷²) + 2⁻³²⁰ + 2⁻¹⁷⁸.

Multiplication by 512·511 gives less than 2⁻¹⁵⁰. This proves (72).
Within this allocation 43 is the smallest integer rate for the
one-word test using these nine worst-case bounds. The one-word term
alone at 42 exceeds the allowance.

Run `python3 -B diagnostics/offset_structure.py` from original.
It checks the arithmetic using integers and rationals. With the
profile and tilts of (71), 39, 40 and 41 missing readings per tile
give sums of 16bⱼ equal to −48028, −44108 and −40164. The 43-bit
cutoff is −44032 for 64 groups. These values concern only the
image part of the test. The earlier rank condition is also needed.

* In dimension two, enumerate two independent binary input matrices
  of three columns and two sign masks with two entries each. The
  template is their output at a specified mask pair, hence depends
  on both inputs. Among 65536 trials there are 4587 hits and 1990
  ordered off-diagonal joint hits. The diagonal and the independent
  column bound pass exactly. This tests the cancellation step.
* On the [dense replay](dense.md) the last 64 positions have just
  12 distinct complete columns of X₂. Mask rows 19 and 24 there
  use T₁ products 36 and 76. Native slot 1564 is uniquely occupied
  and all six response slots are in 36, making the fixed early row
  nonzero. Active native block 266 contributes a whole packet in
  76. Thus the mixed comparison applies, including at the rank-zero
  lift of (62). The zero template covers **all proposals** on this
  prefix. The payment is integrated over the original prior.
* On [the other rank-zero replay](residual.md) the stacked windows of
  input rows 16 and 17 have rank 256 modulo 257, hence over the
  rationals. The deterministic option allows r = 63. At Random(69)
  the actual output has all k independent windows in each group,
  certified modulo 257. It escapes the zero-template group tests.

## What the remaining estimate needs

At exactly the same response energies the rank can vary from one to
128. For a control use positive logical digits of low energy 10000,
middle energy 4750 where 3t+1 is divisible by four and 4300 elsewhere,
and zero high digits. The four-windows are identical. In a second
array change each raw letter's sign independently with Random(68).
All digits have magnitude at most seven, so both energies are
preserved. The second window matrix has rank 128 modulo 257.
At prescribed rounded offsets 671 every fourth column and 300
elsewhere both arrays give

    U = 501187423292, B = 485472079012, H = 16256, M = 15232.

Here M is the minimum if payment is required, checked against all
graph tests. This is a constructed comparison of summaries. No stock
reachability, coverage decision or prior mass is inferred. In
particular a large window rank alone cannot be converted to a
pointwise price pass from the displayed constraints.

I would next bound **the mass of expensive sign and carry patterns
on the high-rank remainder**. A comparison keeping only rank loses
the energies' invariance under sign changes. The two-copy calculation
above permits templates depending on earlier offsets, but a family
of free coordinate signs is far larger than the current template
allowance. A new estimate must bound how often the same two genuine
mask words and earlier cells can realize those energy patterns,
retaining the signed price and multiplicity. No estimate here bounds
that full remainder, pays (33), or discharges a retained stage.

## Verification boundary

The [private checks](OffsetTileScope.lean.in) extend `offset_leaf` to
arbitrary natural rates and `offset_partition` to variable bounds on
fibers. `offset_single` uses a joint conditional cost comparison and
the mass bound for the unique word. `offset_collision` needs the
second-moment estimate including the diagonal. `offset_totals`
verifies both numerical allocations, and `offset_debit` needs the
pointwise split, both bounds and (73) to imply (70). The rank arguments,
the raw comparisons and their stock instantiation are written proofs
and external checks. They are not discharged Lean premises.

The incremental audit checked that every prepared local input still
matched the audited cache before rebuilding OverflowLaw and EntropyLaw.
The frozen comparator passed with the target open. All 131 private
dependency reports, including eight for these offsets, used only
propext, Classical.choice and Quot.sound. The original-module sweep
found no sorry or nonstandard axioms in 2854 declarations across
125 modules.
