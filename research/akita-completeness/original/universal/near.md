# Exterior correction without an attainable far-tail lift

Use the original affine setup law, fixed coefficient table, ordinary query and returned root proposal. Use notation of suffix.md, complete.md and hole.md. Run near.py. There are two results with **different hypotheses**. Neither assumes any rank at all on [1408,2560).

## Root B₀ on the whole exterior

Assume only that the sum of the two native sign deficiencies from 1024 is at most two. Then at all but joint mass below 2⁻¹²⁹⁰ the eight formal root B₀ products are freely variable at fixed prefix P=[0,256), T=T₀, formal D=D₀ and upper product A with z₀. This is a statement about their non-padded coordinates. In particular one can use independent uniform B₀ in the next rank estimates with this price. No such conclusion for arbitrary rank, in particular zero, is claimed.

Use only big directions in [256,1408). Remove at most two native rows as in hole.md so the surviving T readings are jointly uniform. Remove every setup position having any of the eight slice multipliers from either deleted row. This costs at most 22 big positions, since each native row occupies eleven big positions in a single slice. At least 1130 positions remain. Preserve T by at most 1024 big equations. Preserve D and the whole formal product with z₀ by at most 511+4095=4606 scalar equations of complete formal sums. These maps have fixed multipliers before observing T. For concatenated Hankel rank r of an eight-tuple of duals, the rank on raw multipliers is at least

    8·106r − floor(4606r/256)   if r<128,
    8·106r − 4606               otherwise.

This is the chunk estimate of complete.md and the large-r two-sign estimate of suffix.md. The eight slices use disjoint digit positions. For estimating the rank failure, take the surviving products on their **marginal** full grid, at density below two. The deleted values are immaterial to the test. The count ≤2q^(9r) in rank/tile.md and two bits per pivot give less than 1024·2⁻¹³⁰⁰ in total over r=1,…,256. This is strictly below 2⁻¹²⁹⁰ by the strict bit inequalities in near.py.

## Whole 45-product donor comparison

For this result require T **onto**. Call the first 65 big reduced maps of T₁ the fixed maps F. Their multipliers are known even before sampling the setup. Require two further conditions.

1. Remove j≤2 indices from [0,55). Require the remaining fixed readings in that interval jointly independent of T, without any independence among themselves. This means the stacked scalar rank of their maps and T is the sum of the separate ranks.
2. On the big slots [32,256), zero elsewhere in P, take increments preserving F. After imposing at most e extra reduced big equations, a collection of complete formal sums of products on width-256 chunks of total scalar rank ≤L, and at most a arbitrary scalar equations, every such increment can be extended on [256,2560) to preserve T,D,A. All equations here must be fixed before observing the setup. As in complete.md, formal multipliers may have any length. The rank bound L need only hold after F and the e equations. Take nonnegative integers satisfying

       e≤12,    L≤2558,    e+8j+a+floor((1533+L)/256)≤24.

Then the full good-leaf comparison of complete.md through the joint uniform T₁[65:110] on arrival at S₂ holds, at total exceptional mass below 2⁻¹⁸⁷. In particular all other S₂ positions are retained. There is no assertion that the setup prefix and T are independent here, nor any assertion of post-selection freshness at L₂ or of T₂ rank.

To check condition 2 generically, the rank loss of T on the exterior relative to the whole tape, maximized over signs, suffices for e by passing to each sign quotient and using CRT. After this one can take L=0 and a to be the remaining codimension of the projection of the joint kernel of T,D,A in these prefix directions. With j=0 this allows e+a≤19, e≤12. The complete formal option is useful for much larger losses.

### A broad sufficient example

Assume full rank T, and that T alone has a correction through the exterior using an ordinary scalar matrix on width-256 chunks, the same matrix at each offset in a chunk. In particular this holds if every prefix column of the native matrix is a combination of exterior columns with multipliers in the algebra of polynomials in X^256 inside the big ring. Negacyclic rotation by X^256 just permutes chunks with signs. Thus T can be corrected for every prefix and is independent of P, giving j=e=0. Pull back D and the full formal product with z₀ along this correction. These are complete formal sums of chunk products, since each exterior chunk is a fixed linear combination of input chunks with scalar coefficients. Their joint rank is at most 511+2047: on T-preserving increments the reduced product with z₀ vanishes by the identity red(U z₀)=Σ m_b T_b, so the full formal product is determined by its upper part. This gives L=2558 and a=0, with no requirement that A or D can be corrected on the exterior at fixed T.

For instance take unit entries at column 256+b in native row b for 0≤b<1024 and the extra entry X^1792 in column zero of row zero. Set all other entries to zero. These are legal native entries from coefficient values 128^i in plane i of their respective five-column groups. Use the ordinary Boolean point selecting h=1 in Stock.openingEarly so every root opening vanishes. Every root response coefficient has absolute value at most one. The far tail is zero. On the **whole** exterior any T-preserving change vanishes on all active exterior columns, so A cannot change there. In contrast vary slot zero by x of degree <256 and slot 256 by −X^1792 x. This preserves T. With expanded row-zero mask m=m_low+X^256 h, deg m_low<256, the change of the formal product with z₀ is

    x red(m X^1792) − x X^1792 m = −(1+X^2048) x h.

Here h is nonzero since the root mask has 41 nonzero entries at stride 32. The upper part has rank 256 in x. Thus even an attainable-image correction of A on the whole exterior at fixed T,D fails. This example is for the donor conclusion alone.

### Rank estimates

First use the B₀ comparison above. By affine counting, at fixed P,T,D,A the uniform reading can be substituted on good leaves. Any direction passing condition 2 can first be extended to preserve T,D,A, then corrected for B₀ using the first result. Changes outside P do not enter later observations through the formation of S₂ except via these retained root readings. Keep the first 32 setup slots, F, the two early formal B₁ slices and the formal D₁ product as in complete.md. Apart from the fixed direction conditions this costs 1533 scalar equations.

For the preliminary tests and anchor start with the windows of suffix.py except use [32,128) at t=109. Each touched eleven-plane group in this enlarged window is wholly in the raw part of row 109, as checked in near.py. Omit [151,153) and [184,195) in every window. These cover D₀ high and everything from the first D₀ bits to the end of the nonpadding suffix in row 109, by StockFold.suffix. The A₀-dependent part [129,141) is already avoided. The consistency part is known and B₀ high and its first bits use only substituted B₀. For each removed F reading in condition 1, omit also its eight local big positions in the corresponding early B₁ slice. Their starts are 8t or 8(t−27) in the two slices. No omitted reading is used in the early B₁ direction constraints on these windows.

Consequently **for the rank test only**, one may vary the T words feeding the current raw groups, at fixed other T words, surviving early F readings and substituted B₀, using their joint marginal before all other observation values or good events. All preliminary multipliers on these windows are fixed in this variation. D₁ avoids the openings of rows t and 109 as in suffix.md. The F equations themselves have fixed multipliers even for removed readings. The masks for the anchor are prospective and the union uses the unconditioned proposal law. In applying the formal shortening bound, the assumed rank L still holds on smaller supported directions and after more big equations. Rotated copies also have rank ≤L on the big-equation kernel, since this kernel is invariant under simultaneous chunk rotation. Arbitrary scalar conditions cost a only after shortening.

In order 65,109,67,…,108 the preliminary windows have at least 98,96,193 positions respectively before the omissions for F. At most 65,66,108 earlier big products respectively are fixed. Thus there are at least m=30−e−8j free slots per sign before the scalar constraints. Write d=1533+L. By the separate pure-sign tests of packet.md the net price on each sign before density two is at least

    floor((16(1024m−d−a)−2·256m)/3)−32768 ≥17242 bits.

For anchor 66 there are 195 positions before the F omissions and at most 19 possible top planes at a fixed digit coordinate. As in complete.md and hole.md, for rank r the scalar rank is at least

    (86−e−8j)r − floor(dr/256) − a     if r<128,
    (86−e−8j)r − d − a                 otherwise.

In particular rank one gives at least 62, so the full finite-point and endpoint argument of hole.md applies without change. For r≥2 the same top-digit estimate has surplus at least 206 bits before the factor four. These are estimates of the joint rank of the anchor product and the upper product A₁.

After that substitution, test both late B₁ slices on the full [80,216) of complete.md, **without** omissions. The preliminary multipliers and F readings are fixed at this point. The newly supplied uniform T₁[65:110] values do not enter them. Keep the whole formal product with z₁ in the direction constraints. With D'=d+4095 and r the maximum of the two individual Hankel ranks the chunk rank on the chosen fresh slice is at least

    8(26−e)r − floor(D'r/256) − a      if r<128,
    8(26−e)r − D' − a                  otherwise.

Four bits per pivot with ≤16q^(4r) choices leave at least 208 bits before the factor 16. The affine comparison now concludes as in complete.md. The script takes the worst bound over the parameter ranges rank by rank, pays all grid densities, both endpoint prices, all 4096 L₁ proposals in the anchor bound and the earlier exceptional masses. This is joint subprobability accounting with the actual stopping rule.
