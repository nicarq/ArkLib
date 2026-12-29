# Paying the L3 base with separate earlier observations

Fix any input and ordinary query before setup. Use the fresh experiment of [outputlaw](outputlaw.md), S for the first three successes, and p₃ for conditional L3 admission. Use D′, M′, P and R of [spectralbase](spectralbase.md). On the pre-L2 event G below, outside fresh mass below .00072 · 2⁻¹³⁶, we have on S

    1−p₃ ≤ .370 + P((D′+M′−19264)₊)
          ≤ .370 + (√P(D′−9632) + R(M′) √(21200/(512·10⁹)))².

The same statement holds on the union with the second event below at cost below .00203 · 2⁻¹³⁶. Thus one can remove all 226 remaining image values in the [74-image reduction](tripleprice.md) on either event and use its same .605 allowance for low and middle. No independent donors, native lift, rank of 45 T₁ products or conditional rank of the two B₁ slices is used. The trade is a test on earlier affine observations. The mass missing both events and the low and middle conditions still need bounds. This does not prove the third field of [the draw law](../DrawLaw.lean).

The two image comparisons can use different earlier observations. In particular one skips all X₂ multipliers from rows 6–9 and the other skips all from 14,15,29. No comparison needs to preserve the opening data. We use the actual dependence of the T₂ images and the opening on one setup, taking the opening exponential moment conditional on that entire setup. The estimate is a written proof with [integer checks](twolists.py).

## Two lists

Tile z contains products i in [0,300) with (30+i) mod 64 = z. Its size n is four on 10≤z<30 and five elsewhere. Each product supplies all eight columns. In each tile choose disjoint sets of k products to skip in A and k to skip in B. Take k=1 at z<30 and k=2 otherwise. Keep all other products in each list. An image kept in both has coefficient one in both. An image kept only on one side has coefficient two there. The average of these two weighted energies is exactly the actual image energy, including for coincident images.

Fix this choice before setup. One schedule skips every product of these X₂ rows and fills the remaining skips in each tile in increasing product order, first A then B, reserving the specified skips on both sides.

| List | Entire rows skipped |
|---|---|
| A | 11,13,14,15,25,26,27,28,29 |
| B | 0,1,2,6,7,8,9,23,24 |

Each list has 202 products. In the second event set k=2 also at z<10, add row 10 to A's skips and row 3 to B's. Each list then has 192 products. Require the [single-cell qualification](coverprice.md) in this event for the 160 low cells feeding columns 0 through 79. The single-cell proof there applies to these positions with the same charge. It uses just the corresponding cohort of each cell. On its good event the response range per column there decreases from 4·14336 to 2·11347+2·14336.

## Earlier tests

For each list separately take an affine observation tree on the shared uniform setup after fixing the earlier prospective coins. It must fix the X₂ multipliers used by this list. For example use the [affine order](leafprice.md) through X₂ without any rank requirements, or stop earlier and skip readings wherever these multipliers are already fixed. One may use different orders in the two proofs. Each next reading must be affine after the preceding readings. Drop extraneous passage tests before computing a conditional law. Any testing strategy and tie breaking for the list must be fixed before its projection, using only its own earlier observations.

On a leaf designate any whole products in this list as omitted. In every other product retain any subset of the 128 scalar field words. Require joint scalar independence of these affine forms on the remaining directions within this list. One can always take a basis, including the empty basis. Put Kₗ equal to the sum of list coefficients of the whole omitted products in this tile. Bound the total energy of their digits and of all other missing words in column j by dₗⱼ throughout this leaf, multiplying by the list coefficients. Identically zero images cost zero. Constant words can be evaluated on the leaf. Each other missing word costs at most 64 times its packed weight 1 or 2 before the list coefficient.

Use a spectral shift aⱼ of 0 if either comparison has three complete retained products in this tile, 1500 if either has two, and 5500 otherwise. One may use the [three-image marginal](../l3/spectrum3.md) with its permitted rank deficiencies for the zero shift, or a separate full pair in this list for 1500. Choose any such witnesses within the respective earlier observation before the comparison.

Take Hⱼ from the [singleton high calculation](tilegram.md) and eⱼ=0 outside the opening. For z<30 use eⱼ=0 if the X₂ row passes the [40-word certificate](coverprice.md). Alternatively, for an upper bound vⱼ on its opening energy at every point use eⱼ=vⱼ−5200 on that row. This allows vⱼ=0 for a zero row or 14336 always.

The remaining test of G, evaluated before the L2 masks and endpoint, is

    Hⱼ + aⱼ + eⱼ + (d_Aⱼ+d_Bⱼ−4800(K_A+K_B))/2 ≤ 2200

in every column. For example, if the rows have certified or zero openings and Hⱼ≤2200, it suffices that each list separately has full projection on its nonzero products. Here one may discard any number of products known to vanish on the respective leaves. Each list starts with at least three products per tile. If neither comparison has three remaining, both have at least one omission, covering the 1500 shift. If neither has two, both have at least two omissions, covering 5500. In particular arbitrary structural zeros require no further test. This example makes no assertion about how often the projections hold.

## Spectral and opening costs

Use the tables U,V,C of [tiles](../l3/tiles.md), [spectrum2](../l3/spectrum2.md) and [pairprice](../l3/pairprice.md). In ordinary units write T for the soft table of [coverprice](coverprice.md), which dominates C. The checker verifies

    C(i) ≤ T(i),   V(i) ≤ T(i+30)+.00005,   U(i) ≤ T(i+110)+.00005.

Continue the tables by their last values. Apply the two- and three-plane exceptions separately in each list. Both comparisons remain valid when their common good event is tested on the original draws. We pay for both before using whichever spectral shift is better.

On each certified opening row use a wholly nonsingular family as in coverprice. Charge at most 30·144·81²/q⁸ for lack of such a family, with q=2³²−99. Let c be the integer histogram charge of a 40-word plane, zero through the mode and floor(4 log₂(M/h)) above it for grid multiplicity h and modal multiplicity M. Let C_z be the multiplicity-weighted average within that family of the sums of its eight charges per group. For each column take u=max(104,ceil(Oⱼ/50)), where Oⱼ is actual opening energy. The options (s,u) of coverprice.cover permit

    Σ_{j in z} sⱼ/10000 ≤ C_z.

Indeed the per-column weighted average charge is at most 606, within the inversion interval. The concave majorant and inverse in coverprice apply separately to each column. All indices 104 through 287 occur. We impose no cutoff on C_z. For deterministic opening rows take u=104 and s=C_z=0. For nonopening tiles use u=s=0. In all cases Oⱼ≤50u+eⱼ.

Put t=2.3, λ₅=.0056, λ₄=.0023 and κ=t(10λ₅+20λ₄)=.2346. Conditional on the entire setup and the earlier draws, the fresh endpoint gives

    E[1_good 2^(t Σ_{z<30} λₙ C_z)] ≤ 2^L,
    L = log₂(2·10! η⁴⁰ (E_grid 2^(κ c))⁸) ≤ 33.16459938,

with η=2³²/q and good requiring the specified nonsingular families. For a single row, apply Jensen within the chosen family at tilt κ. Sum over the two possible families, dropping every determinant test except that of the current group. The nonsingular preimage bound in coverprice costs 10!η⁴⁰ on its grid, whose eight planes are independent. The multiplicity weights of each family sum to one after normalization. Across rows use Hölder with weights tλₙ/κ, which sum to one. Deterministic rows contribute at most one in place of this bound. This is a uniform conditional estimate also with the complete T₂ values fixed.

## Two cutoffs

Complete every missing word in a product not designated omitted with an independent grid word, used only in the calculation. The true energy of each retained scalar digit is unchanged. At column j in a list let X₁ and X₂ here denote the completed sums of energies of the coefficient-one and coefficient-two products respectively, before weighting and excluding whole omissions. Use

    I = ceil(X₁/50) + 2 ceil(X₂/50) + 96 Kₗ.

The actual image energy at j is at most 50(I_A+I_B)/2 plus the averaged d−4800K in G. The dummy grids need no conditioning. On each comparison leaf the completed marginal is bounded by ρ=1.001 times the full independent grid since η^(202·128)<ρ. The two lists need no common conditional law.

For the independent grid the counts of I are obtained by convolving the two rounded energy distributions and shifting by 96Kₗ. The checker allows every omitted count in each class, including all. Use the following limits.

| n | k | l | J |
|---:|---:|---:|---:|
| 4 | 1 | 688 | 882 |
| 5 | 1 | 807 | 999 |
| 5 | 2 | 852 | 1041 |

For each list and column charge ρ·2⁻¹⁶⁰ for I>l. In opening columns charge another ρ·2⁻¹⁶⁰ for I+u>J with I≤l. To see the second bound, J≥l+104. Otherwise exceeding it requires a nonsingular group of the chosen family with I+ceil(28E/250)>J, where E is that group's unweighted 40-word energy in this column. This follows because the opening energy is 28/5 times the multiplicity average. At fixed setup and dummy words use the 24 groups' conditional grid comparisons. The exact convolution with I checks the bound including 24·10!η⁴⁰. Integrate I by its earlier comparison only after removing the opening. No independence of X₂ and T₂ has been used.

## Integrating the two lists

For w=60 on opening columns and 25 otherwise, let F be coverprice.response on T in ordinary units,

    F(y) = max_b [T(y+b) − w(50b−49−19264)₊²/10⁹].

The integer b ranges from zero through the upward-rounded response cap in units of 50. Use the reduced cap only at j<80 in the second event. For y=44+5·1{80≤j<272}, the spectral and high bounds and G give, outside the exclusions,

    1−p₃ ≤ .00005 + P((D′+M′−19264)₊)
           + (1/512) Σⱼ F(ceil(y+u+(I_A+I_B)/2)).

The integer b=ceil((D′ⱼ+M′ⱼ)/50) justifies the response subtraction pointwise. The binary contribution is at most 224 on the indicated columns. For each type use an increasing convex majorant g of F(ceil(x)) up to y+J on opening columns and y+l elsewhere. The checker takes the maximum of nonnegative-slope affine lines through (i,F(i+1)) on each required integer. Monotonicity proves domination between integers.

At i≤l define

    D(i) = max_{(s,u), i+u≤J} [g(y+i+u) − λₙ s/10000].

Use only (0,0) off the opening. The options contain the actual u outside the cutoffs. By convexity the last sum of F is at most

    Σ_{z<30} λₙ C_z + (1/2) Σ_{lists} Σⱼ D(Iₗⱼ).

Exponentiate at t and bound the exponential of the average by the average of the two exponentials. First use the conditional opening bound above. For each remaining summand discard all restrictions except its own list comparison and I≤l in that list. The resulting expression uses this list alone. It does not require its earlier law to retain the X₂ opening rows, the other list, the high tests or any later passage. On the completed grid all columns factor, including the eight planes of a single image. For each column the checker maximizes log₂ E_grid[1{I≤l} 2^(tD(I))] over all possible omitted counts. With column multiplicities 80,160,32,240 the sums are bounded by 252.20130256 and 246.78605136 for the two events respectively. Calling this sum W, exponential Markov outside another ρ·2⁻¹⁵⁰ pays

    .00005 + (W+L+150)/(512t) < .370.

The corresponding upper bounds are .369757 and .365158. In particular the common comparison does not pay a separate opening tail at worst-case setup price.

## Total cost and checks

Charge 512·2⁻¹⁶¹ for singleton highs and the shared determinant loss above. Per event charge

    ρ [2(2⁻¹⁴⁸+2⁻¹⁵¹+(512+240)·2⁻¹⁶⁰) + 2⁻¹⁵⁰].

For the second event also charge 2⁻³²⁰+160ρ·2⁻¹⁵⁴ for low cells. This proves both stated costs. Run PYTHONPATH="$U" python3 -B twolists.py with U the original/universal directory, after the prerequisite checks of the linked notes. The check uses integer exponential upper bounds and reciprocal logarithms from spectralbill. No observed setup samples enter it.
