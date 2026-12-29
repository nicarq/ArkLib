# Limits on changing the observation order

Consider the unmodified experiment of [Challenge.lean](../Challenge.lean). Changing which earlier readings are kept cannot give the five independent donor rows of [scorewide](scorewide.md) on all inputs. Even the one-row premise of [colorproof](../terminal/colorproof.md) fails on a dense request with every native coefficient and every native digit nonzero. These are obstructions to the comparison for **all nonnegative tests**. They do not imply large failure probability of the prover or rule out inequalities for a specific score.

Run `python3 -B donorbarrier.py` with assertions enabled. The script checks the elementary counts and prices in this written argument. Use [StockSource](../StockSource.lean), [StockFold](../StockFold.lean) and [StockSampler](../StockSampler.lean) for the layout, packing and admission. Write D=2048 and q=2³²−99. One X₂ row has 1024 cells of 128 logical digits. Its full uniform grid has 524288 bits. Packing is injective on the integers by the singleton and determinant-two pair formulas.

## An unconditional support test

Suppose the support of X₂ has size at most 2ⁿ. Project to d whole cells, even allowing their addresses to be chosen after seeing the array. The set of possible ordered answers has size at most 2ⁿ 30720ᵈ. Its mass on an independent radix-16 grid of those cells is at most

    2^(n + 15d − 512d).

This is a single test on the digits alone, obtained by taking the union over all choices of addresses. It also applies to disintegrations with arbitrary retained variables and mixtures of such comparisons. Allowing a density factor multiplies this bound. Any missing mass must be charged separately. For fixed addresses omit 15d.

To count supports it suffices to encode enough observations to reconstruct X₂. The encodings below never include a setup prefix by default. Each field word costs 32 bits. A formal product of degree parameter d costs at most 2d−1 field words modulo q. Each branch of the two compression rounds costs at most 255+127 words by storing its two formal outputs. Their reduced values give the next bits. All stored formal and quotient outputs suffice modulo q because the ensuing decomposition and negBits use field reduction. Only selected masks need be encoded. The L1 point costs 26·128 bits. No claim about conditional distributions of the encoded observations is used.

## Sparse input, even one unconditioned donor

Use the zero ordinary query and a single coefficient one at index 2048·512·1023+1. The only active native row is 1023, containing X in its first slot. Its T₀ value determines big setup slot zero by multiplication by −X^(D−1). The opening vanishes because the query selects h=0 whereas this coefficient has h=1 in openingEarly. The root response is the expanded mask shifted by X in slot zero, with no wrap, and all digits beyond its first radix-eight plane vanish.

Store the active root mask in 128 bits. The root data in field words suffice as follows.

* Store T₀ in D words. The upper quotient A₀ is determined since the response uses just setup slot zero. Consistency and D₀ vanish.
* Only the final B₀ slice can be active. Store its 511 words and 255+127 words for the Y compressions. The H branch vanishes.

In X₁ only rows 0 and 109 can be active. The T₀ digits start at 16768+11·1023=109·256+117, followed by the suffix within row 109. Row zero uses just its first slot, so T₁[0] is known. Store two L1 masks in 2·129 bits and the L1 point. Store T₁[109] in D words, A₁ in 2047, B₁ on the first and last slices and D₁ in 3·511, and both branches of compression in 2(255+127). This determines all of X₂, including the L1 consistency.

Thus n=302370 and even one row assembled from arbitrary cells has grid mass at most 2⁻²⁰⁶⁵⁵⁸ on the true support. After including any selected L2 mask tuple the entire first plane of the response has at most 2³⁰⁶²⁴⁰ possible values. Any law uniform within the parity classes of all its entries, allowing even arbitrary mixtures of parity vectors, puts at most 2⁻⁸⁶⁹⁷⁶ on this support since 3·131072=393216. In particular the full first-plane distribution used in [shape4](../terminal/shape4.md) cannot be obtained by averaging away the earlier observations, even if all the parities are free to depend on each other. This does not settle the scalar exponential inequality there.

## Dense input, even three unconditioned donors

Take **every** field coefficient equal to 270549121, the sum of 128ⁱ for i=0,…,4, and the zero ordinary query. Every big native slot is the same all-ones polynomial. The openings are identical and nonzero. Store the common root response in 17D bits since the absolute bound is 1024·51, and the sum of the root masks in 13·64 bits since each entry has magnitude at most 2048. The latter suffices for consistency. Store one common T₀, the A₀ quotient, one B₀ formal product since the eight slices are identical, D₀ and both compression branches. The field word count is

    D + 2047 + 2·511 + 2(255+127).

All of X₁ is now fixed. The first 60 rows read a sequence of period six big slots, hence repeat after three rows. Rows 60 through 64 lie inside the opening sequence, which has period eleven big slots since each opening fills eleven 256-word planes. Rows 66 through 108 lie inside the T₀ sequence, also of period eleven. For **both** sets of period-eleven rows their T₁ products are determined by the same eleven big setup sums

    Σ_{0≤j<256, j≡a mod 11} U[j],       0≤a<11.

Indeed each multiplier is constant over its residue on each row. Record these sums, three products for the early rows and the products at 65 and 109. Store all 110 L1 masks and the L1 point. The L1 field word count including suffix is

    16D + 2047 + 5·511 + 2(255+127).

The support bound is n=1461646. Thus **three** arbitrary rows, even assembled from adaptively chosen whole cells and without any retained readings, have independent grid mass at most 2⁻⁶⁵¹³⁸ on the actual support. In particular even discarding all observations other than the five proposed donor rows cannot give their joint grid.

## Dense input, one conditional donor or two unconditional donors

There is a simultaneous event of mass above .99 through L2 on which every choice of donor row has a distinguishing test. A conditional test may read the complementary X₂ cells. A two-row test reads only the two rows. For each fixed choice the independent grid probability is below 2⁻²⁰⁷, uniformly in the complement in the conditional version.

* In each response row 0 through 11 take the first three complete cells of high digits. Require all their logical digits in [−5,5]. Each chosen digit fails this test only for magnitude of the L1 response at least 1400. At the first L1 proposal the conditional sign bound with variance proxy 110·31·4² gives a union cost below 1/6000 for all twelve rows. The grid price per row is (11/16)³⁸⁴.
* Rows 12 through 15 each contain two equal complete opening cells of O₁ because their X₁ source rows repeat after three or eleven rows within the indicated ranges. Rows 16 through 22 each contain two equal complete cells from T₁[0:60]. Row 29 contains a padding cell. Each grid price is at most 16⁻¹²⁸.
* Each row 23 through 28 contains a whole product with index t in [66,109). Outside this row is an identical product at t+11 or t−11. This gives the conditional test. For two rows both in this range, all the T₁ digits used have indices in [60,109). They are determined by the common T₀, the eleven setup sums and T₁[65], since the ordinary opening is fixed. Therefore their support has at most 2^(13·32D) elements, with grid price at most 2⁻¹⁹⁶⁶⁰⁸.

These tests survive adaptive choice by a union bound over choices. For example, thirty one-row comparisons at density two cover less than 2⁻²⁰¹ mass of this event. Moreover the T₂ images of rows r and r+3 coincide for r=16,17,18 in each band because the raw T₁ sequence repeats every three products throughout rows 16 through 21. Thus the full joint image comparison cannot hold there either. Separate lists splitting these copies are unaffected by this particular obstruction.

For the mass assertion take the first passing attempts to be the first draws. The [early admission bounds](../../carry/argument.md) cost less than .0033, 10⁻⁸ and .0048 for root, L1 and L2. The high-digit test is on that same first L1 attempt. We can even include **all thirty X₂ rows nonzero** at additional cost below 10⁻⁸. Here are details.

The first root response is nonzero outside probability 2⁻¹²⁸ by fixing all but one mask and using injectivity of multiplication by the nonzero native polynomial modulo Xᴰ+1 over the rationals, as in [nonempty4](../terminal/nonempty4.md). T₀ is nonzero outside q⁻ᴰ. Thus X₁ rows 0 through 64 and 66 through 108 are nonzero by their repeated patterns. Every local column of X₁ has an active entry since rows 66 through 108 traverse all eleven phases there. For each response row of X₂ choose one complete triple of planes from a local column. A zero L1 response there costs at most 2⁻¹²⁹ on the fresh draw by the same injectivity, and a passing nonzero one has nonzero digits. For rows 12 through 15 choose one whole O₁ from source row 0,32,66,96 respectively. At least one lane is a nonzero multilinear polynomial in twelve extension axes since it has a nonzero Boolean value. Its zero probability is at most 12/q⁴ by the extension evaluation of [earlytrace](earlytrace.md). Finally rows 16 through 29 each contain a cell from one of T₁[0:65] or T₁[66:109]. Use the individual comparisons of [marginal](marginal.md), dropping unneeded tests before bounding the mass. All interior rows here contain a complete active T₀ product. Each chosen cell vanishes with probability at most (2³²/q)ᴰ 16⁻¹²⁸ apart from the joint exception 2⁻³²⁰. The sum fits the claimed cost.

## Consequence for an all-input proof

These examples preclude extending the grid hypotheses themselves in [complete](complete.md), [scorewide](scorewide.md), [mixedpair](mixedpair.md) and the whole-row comparison of [colorproof](../terminal/colorproof.md) just by postponing observations. They also distinguish a full first-plane law from the one-sided scalar tests actually needed downstream. A proof using [spectralbill](spectralbill.md) may still bound its residual test directly after fixing X₂ and averaging the prospective masks. The same holds for bounding the two trace moments of [reflected](../terminal/reflected.md) by positive tests. Neither residual bound is supplied by this support argument. No new assumption on the honest experiment is made.
