# Simultaneous paired columns and the order of the L3 comparisons

Use suffix.md under exactly its input hypothesis, and run python3 -B cover.py. The individual-pair assertion alone would not license integrating the 512-factor product in original/l3/earlier.md. This extension covers that product at an explicit price. All bounds here concern laws of the existing observations, without any change to the sampler.

## Thirty-two windows

For g=0,…,15 and h=0,1 let J(g,h) consist of all 512 j except

* 224≤j<352 with (j−224) mod 16 equal to g,
* 384≤j<416 with j mod 2 equal to h.

Then each window has 488 paired columns. Write p_j for the proportion of windows containing j. It is 15/16 on the first region, 1/2 on the second, and 1 elsewhere.

There is a **common** joint exceptional set of mass <2^−164 in the root comparison and the later comparisons, such that nonnegative upper bounds involving any single J can be integrated on its comparison after discarding good indicators. More precisely, in each term keep the common good indicator up to that comparison and use a dominating expectation with the indicator removed. Along with the non-suffix data in suffix.md retain every suffix cell of S₂ in the window, simultaneously. The 45 full products T₁[65:110] then have independent uniform field replacements. The retained readings here comprise the entire formal D₁ and early B₁ products, both late reduced B₁ products, one 128-word half of the upper product of each late slice, and all A₁ upper intervals except g. The last forced zeros of formal products are deterministic. All compressed cells are computed from the retained prefixes and reduced values. The retained A₁ intervals and late B₁ readings themselves have independent uniform replacements on their nontrivial coordinates. This statement does not grant such a replacement for D₁ or early B₁. In particular no assertion about the distribution of the first 65 T₁ rows is made.

## Proof

Use the substituted root law of suffix.md. Retain now all of D₁ and the two early B₁ formal products. The scalar count including D₀ is ≤2044. The non-anchor T₁ argument is unchanged, since 2·(26·1024−2044)−32·1024>16000. Proceed with anchor 66 using n=208 slots and the same 109 preceding ring equations. The dual ν of the A₁ upper reading now omits just the specified interval of length 128 (127 if at the final forced zero).

For Hankel rank r≥32 charge 2(99r−2044) bits before the projective count in suffix.md. For r≤31 use the recurrence argument there. Even after trimming at most r positions across the ends, the omitted interval supplies at least r consecutive zeros. Thus h is supported at the two ends, possibly both. If their exact lengths are u and v then u+v=r by the disjoint triangular blocks. There are at most 2(r+1)·2^(32(r−1)) projective possibilities. The image rank on the directions is at least

    R = 208e − floor((109·256+2044)/floor(256/e)),    e=ceil(r/2),

by using the longer endpoint and the shift lemma. Charge at least max(2R,(8R−42r)/3) bits before rounding down. For the second bound select r independent digit-coordinate columns of the one-slot rank-r map including mask multiplication, the same positions in each of the 208 slots. These columns span all the columns even after testing on the lifted directions, as each digit coordinate belongs to one big slot only. Choose the scalar pivots within these columns. At each fixed position at most 21 of the 208 cells have a top digit, by the exact phase check. Thus at most 21r pivots are top, with two bits each and ≥8/3 bits per lower pivot. Summing the prices including the field grid, the 4096 prospective proposals and all sixteen choices costs <2^−165.

For B₁ impose all T₁ equations, the 2044 scalar constraints, and **the entire formal** product U times z₁ with 4095 scalar equations on the directions. This is allowed in the rank test only: after T₁ is fixed it preserves all relevant A₁ intervals. It is not an additional observation before using the anchor estimate. Each formal product has the shift property of suffix.md, including this degree-2048 product since its end positions are also chunk boundaries. Continue on [80,216) as there. The two late products use fresh digits throughout. A dual of the reduced and one-half upper reading of each slice yields exactly the same low-plus-high Hankel structure at degree 256, with a missing interval of length ≥127.

Let r be the larger of the two individual ranks. For r≥36 the scalar rank is ≥8·26r−6139. The two-dual count at rank ≤r is at most 16q^(4r) by summing the Hankel counts, including r=256. For r≤35 the missing interval and recurrence force just one endpoint, since each included interval touches only one end. There are ≤q^(2r) choices. The eight-chunk estimate on the higher-rank component gives rank ≥8·136r−floor((110·2048+6139)/floor(256/r)). Four bits per pivot suffice in both cases. The total including all windows and density is <2^−510.

These tests are on the proper affine leaves: the anchor test is evaluated before using T₁ values, and the late correction test depends on those values but precedes the late B₁ readings. A failure of any later test can be bounded on the appropriate earlier good leaves and integrated under that earlier comparison. On their common complement one may drop the other windows' indicators before using the particular late B₁ comparisons, then drop this window's own indicator after the uniform replacement. This is domination of nonnegative integrals on good paths. Use bounded events to pay for excluded paths once before exponentiation.

## Transfer of a product

Let the T₂ comparison be valid on the actual history, including the L₂ point and selected mask. As in original/l3/earlier.md write b=512 divided by the T₂ group size. After the T₂ rank step and the designated cutoffs, take the usual upper bound

    density · 2^(−a·L) · ∏_j F_j(a),
    F_j(a) = (E_grid[1_cut 2^(a C_j)])^(1/b).

Here L is the fixed Markov threshold in these units and C_j is the actual price on that column on the grid. The argument needs a single family of prices and cutoffs across the tilts. Delay any spline or high-plane majorizations which depend on tilt until after this step. The inequality for this product already used the T₂ group hypotheses. No alignment of their groups with J is needed.

For a common tilt a, pointwise AM-GM majorizes this product without density by

    (1/32) Σ_J 2^(−a·L) ∏_{j∈J} F_j(a)^(1/p_j).

This sharp form rescales the outer power only. The weighted mean of the exponents of each F_j is exactly one. A slightly larger version replaces F_j(a)^(1/p_j) by F_j(a/p_j) by probability-space Hölder. Thus using the first form in the W calculation only requires changing the b parameter of the spline to b p_j in affected columns.

For adaptive tilts a_J>0 chosen at the actual earlier history, take the harmonic mean a and weights w_J=a/(32a_J). Then Σ w_J=1, Σ w_J a_J=a and Σ_{J containing j} w_J a_J/p_j=a. Log-convexity of F_j and F_j(0)≤1 give instead

    2^(−a·L) ∏_j F_j(a) ≤ Σ_J w_J 2^(−a_J·L) ∏_{j∈J} F_j(a_J/p_j).

For integration one can replace each weight by a_max/(32 a_min) over the allowed tilts before changing any observation law. A window-specific maximum bin is then allowed. In particular the indicator for a nonfirst bin implies the existence of an offending j **in that same window**. A bin paid entirely by overflow needs separate treatment, for example by first excluding the union of all individual overflows under the single-pair theorem. If no shared cutoff and price are available, use the union of the 32 window exceedances before choosing tilts, paying five bits.

Apply the L₂ proposal multiplier on the actual S₂ first, as in earlier.md. If a common failure is charged before removing passage use the actual law there. After moving to a prospective proposal, each window term is now eligible for the comparison above whenever it uses only the retained data. Convert the independent T₁ fields to one common 8-plane radix-16 grid per product at density (2³²/q)^(45·2048). All disjoint cell positions within the window have independent logical digits under this last grid. Earlier score or arm selections must be removed after employing their pointwise implications; the argument does not condition uniformity on the indicator for any bin.

## Which hypotheses are still needed

* Every W and H in a window uses exactly its own 60 cells and the mask. All five or six supplied donors per response cell are disjoint. One may discard a sixth or vary the number in a sharpened arithmetic estimate. The m=11 tables of earlier.md are not valid for m=5.
* Columns 232…239 receive the L₂ opening of row 29. This opening uses the entire row, including omitted suffix cells. A deterministic bound of 14336 per opening cell works before the window split. Alternatively a separate Hölder step and a one-row opening bound may be used if its loss is priced. Other L₂ openings use rows entirely retained. In particular rows 24…28 lie wholly in the new raw products and remain jointly uniform on the grid. This permits the protected-face technique of original/terminal/early.md for these rows with recalculated exponents and counts. Inside a Cauchy split the effective spline power changes again; if a response column is absent use factor one.
* The product integration must keep its window until donor variations are finished. Then original/terminal/weighted.md can use its union over the single offending j within the window, since the bin test can be on non-donors and prospective masks alone. The full early weighted pricing additionally requires the shape weight to stay fixed under the separate T₀ variations and adequate bounds for the first 65 T₁ readings. Those properties of the constructed family do not follow automatically here. In particular D₁, early B₁, and the actual root quotient cannot be treated as fresh without further estimates.
* The original/terminal/raw.md endpoint argument is a separate single-j comparison to use only after such a reduction to single weights. Its retained sets for different j are not simultaneous. Its fixed family includes zero E₀ and a fresh root quotient. Applying it on new inputs requires checking or replacing both, as well as controlling the non-fresh scalar products mentioned above. No uniform numerical L3 exhaustion estimate is claimed here.
