# Two low tiles with dependent root opening

Use the two conditions of [dshift](dshift.md) on each applicable root proposal. In the two-tile comparison of [lastcolumn](../terminal/lastcolumn.md) remove the far-tail lift. All four grid rows and all charges for this comparison persist. Use [twotiles.py](twotiles.py) with [tilejoint](tilejoint.md) and its prerequisites. The later pure scalar price requires a separate argument.

## Held observations

Take the M-only comparison of [fixedpair](fixedpair.md), on the indicated marginal after separating the two positive integrals. Once the independent pair for row 18 or 25 is supplied, keep Ω of tilejoint except replace [256,640) by just the two high readings on row 12 of T₂. Their multipliers use only the early L1 openings and are fixed before setup. Keep all four low products E of lastcolumn for the tests. In the inactive case project the observations to the two low products for row 6, as there. Hold Ω⁻ obtained from the new Ω by removing the high row-12 readings. This is the same Ω⁻ as in lastcolumn. In particular use the same prior exclusion at threshold 2⁻²⁰ with [near](near.md) for the 45-product comparison. Its charge is below 2⁻¹⁶². The first 32 slots held in that comparison suffice for Ω⁻. Both variants of fixedpair on M retain the needed earlier readings, with no need to retain any successful rank indicator after its use.

Work on [16,256) with the complete formal constraints of dshift. These are also complete formal sums on chunks of width 128 by splitting each original chunk into two, absorbing the powers of X into the multipliers. Extend through [640,2560) by dshift and repair B₀ last by the high correction of fixedpair retaining the row-12 pair. Its exception below 2⁻⁴⁹⁰ includes testing the larger four readings there. The high products need no intervention on the original [16,256) increments. On these increments the preliminary scalar cost including E becomes

    a=2558+3·511+255+4·128=4858.

In particular the first Y compression of the root is imposed. The postulated constraints are imposed before the final extension, and all later estimates use their direction equations only.

Use the candidates, order and affine count of tilejoint. For the probabilities of rank failures, first use near for the 45 products, upper and late readings. Drop the new high readings as values and use the B₀ substitution of near at fixed first 256 slots and T,D,A. The direction maps in the tests below require no actual high setup values. After dropping unused readings the first 256 slots, substituted B₀ and prospective masks may be held on the T grid. No independence from D or A is claimed. The high correction and earlier costs fit 2⁻¹⁷² before the projection factor two of tilejoint. Use its common density and L1 prospective factor below three.

## Two sizes of window

From raw_window(E,i) of tilejoint remove columns 151,152 and [184,195) except 191 to give the small window for each interior i. At the large window add back the addresses 64b+j≥16 for b=0,1 and 3≤j<39. The small windows avoid all D-sensitive positions of [dshift](dshift.md). The direct E multipliers from the response use columns 128 through 149, missing the D positions. In the large windows list the 2047 possible upper-product coordinates of A₀ at cost at most 32·2047 bits. That is a union over values on the unrestricted T marginal. After this list the required multipliers on those windows are fixed in the indicated T variations, since the varied words avoid the full response strip as checked by window(). The small windows require no list.

Write m for up to 10303 additional scalar equations with fixed coefficients. First test for a relation whose transformed Hankel sequence has rank x≥1024 on any one interior row. Test that row last on its large window. There are at least 88 big positions of surplus after the 109 big equations. By the direct estimate of tilejoint the margin in bits before common counts is at least

    2(88x−a−10303)−32(2x−1+2047) ≥ 18894.

This also handles a relation on the interior products alone, since any nonzero reduced dual has rank at least 1024. After this test every transformed sequence in a surviving relation has rank below 1024. They must all coincide. Indeed by [rawpin](rawpin.md) adding a nonzero reduced difference on one sign raises a rank-x sequence to rank 1024+x, and a two-sign difference gives at least 2048−x.

For a common sequence of rank x the other 42 reduced equations can be left out. With p big positions of surplus after F and the two endpoints put

    R(p,x)=px−loss(x),

where loss is the function of tilejoint using d=a and h=256. The anchor attaining the largest small window gives p=75. The ordinary margin there after the sketch is

    max(2r,floor((8r−44x)/3))−32(2x−1),     r=R(75,x)−m.

At m=0 this is at least 214 bits for 9≤x<1024. Rank zero forces all duals zero by injectivity. We next handle 1≤x≤8 at m=0.

## Several disjoint bases

The eleven rows 66–69, 71–74, 93,94,96 have a common small window of 141 positions. Vary their full raw groups together, before any T-dependent selection. All nuisance multipliers on this window remain fixed. In particular the D₁ directions avoid all eleven opening positions as well as opening 109. For a fixed common sequence of rank x, the masked Hankel tests on each position have the same output space, the image of its Hankel matrix. After the equations on the window the rank is at least r=R(74,x).

In one such position and row, use occupied L1 mask sites at non-boundary multiples of 16 whose reflected 256-word chunk has ordinal at most six. There are at least 60 eligible support sites before checking occupation, by the eight consecutive chunk ordinals. At site l write h=2047−l and take the 2x consecutive letter indices h−x+1 through h+x. They are in the same chunk. These blocks are disjoint across all selected sites, positions and rows.

Each block alone spans the Hankel image at the position. Here is a verification including endpoints. Write P_j for reduced multiplication of the mask by Xʲ and g for the finite part of the homogeneous Hankel divisor, with multiplicity b at infinity. The quotient coordinates are reduction modulo g and the last b coefficients. At each step within the block P_{j+1}=XP_j except at j=h, where the additional term is −(1+X²⁰⁴⁸) times the signed mask coefficient. By spacing, the last b coordinates vanish except on the last b columns in the first half of the block, where they form an invertible triangular array. This uses x+b≤16. In the remaining first-half columns and in the second half, reduction modulo g spans the ideals generated by P_{h−x+1} and P_{h+1} respectively, since each run has at least deg g consecutive powers. Together they contain the unit 1+X²⁰⁴⁸ modulo g. This proves the span, including the cases b=0 and b=x.

If every position has j such occupied sites across the eleven rows, assign one per position to each of j collections. After restricting to r independent output coordinates, each collection spans, so one can choose j disjoint bases of r columns. At fixed earlier data their choice uses the coefficient maps, masks and prescribed dual only. For even j the probability of a prescribed right hand side is at most

    [ (1+1/(4·8³))ʲ [u^(7j/2)](1+u+⋯+u⁷)ʲ / 8ʲ ]ʳ.

Indeed first fix all unchosen low letters. A word with a chosen letter has at most four equally likely top possibilities if any of ordinals 7 through 9 is nonzero, and otherwise at most five candidates of point mass at most 1/4. Averaging the enumeration factor costs at most 1+1/(4·8³) per chosen letter. For each fixed top list bound the unrestricted eight-letter concentration by Fourier inversion and Hölder across the j bases. Each transpose is invertible, giving the j-th absolute Fourier moment of a single letter to power r. This is the displayed central coefficient by evenness, with no field wrap.

By [Stock.masks](../StockSampler.lean) each prospective row has independent support rank in [0,2⁹⁸). The probability some position has fewer than j sites is at most

    141·2^(−11·98) Σ_{k<j} [uᵏ](Σ_{i=0}^31 binom(60,i) binom(68,31−i) uⁱ)¹¹.

Keep only 60 eligible sites per row for this bound. Charge failure at j=24 in full. Otherwise use j=64 if available, and j=24 times the failure bound at 64 on the remaining histories. Count at most 4q^(2x−1) sequences at each rank in the latter two estimates.

## Late readings

Keep the slice windows W of lastcolumn with 92 and 196 positions and no further deletions. For larger individual Hankel rank l put

    need=32l+64,     m=min(R(8(|W|−67),l),2047+need).

Use the independent random sketch of tilejoint. In the rank calculation keeping that sketch exclude every common sequence of rank at least m−need+1 below 1024. The preceding ordinary margin for these ranks is at least 584 bits after subtracting 32(l+1) for the sketch row spaces. Higher ranks and raw relations use the large-window estimate above. Thus the common-sequence space has dimension at most m−need, by the pencil argument of rawpin with maximal rank at most 1023. Indeed the two minimal recurrences have least common multiple of degree at most 2046, within the same homogeneous kernel range. Since the raw projection is onto with and without the sketch, the loss in rank of the upper projection is at most this dimension. At least need sketch dimensions therefore survive. Finish with the same late test as tilejoint, with margin 256 before the factor sixteen. Its proof compares only the earlier 45 products before varying the late digits. The parameter m refers to a hypothetical sketch and is never observed on the retained law.

With the common counts and projection cost, check() gives total price below 2⁻¹⁴⁹ for the two-tile substitution. Use the same projection to Ω⁻ as lastcolumn after integrating the openings and low columns, discarding the two row-12 values. This argument retains no high slots when applying near.
