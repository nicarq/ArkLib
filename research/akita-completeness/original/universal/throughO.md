# Releasing the actual A₁ quotient through a retained opening

Use the actual setup and the prospective-mask comparison in [hashM.md](hashM.md). Keep its B₀ and B₂ substitutions. At each of the ten separate intervals J=[j,j+8) with j=0,8,…,72, the product Y(29,j/8) entering X₃ row 11 can be replaced by an independent uniform field product through every other actual X₃ cell on J. More precisely the comparison law with this independence is within **2⁻¹⁵²** of the prospective marginal, averaged over the L1 proposal and point, before selection charges. Requiring the actual marginal of the other cells costs at most twice this. The comparisons hold separately, with no joint claim over different J. They need no D₂ data on J and do not preserve these data elsewhere. No condition on the opening query is used.

## Tests and geometry

Keep the exterior B₀ hypothesis of hashM.md. For each J let C and W be the X₂ and X₁ column sets of [piecesM.md](piecesM.md), adding to the excluded set V the entire X₁ column sources of each X₂ response row whose **opening** is needed in row 6 of X₃ on J, as well as each whose T₂ product is needed. Concretely C contains floor((512v+k)/3) for v=0,…,5 and k∈J. Write R for the set of X₂ row indices entering the required openings and T₂ images. Remove from [0,256) all floor((1024v+c)/48) with v<12 and either c∈C or v∈R, 0≤c<1024, leaving W.

For at least twelve anchor choices a in [94,109), require the first rank test from hashM.md at row a and columns W, holding **all** setup bands 0 through 9. That is, the native groups meeting W in this row should be jointly onto through all other native words, these ten bands, D and Q₀. No simultaneous requirement across different anchors is imposed. The unit reading example of hashM.md meets all fifteen individual tests, since the groups are above native index 639. Each anchor is an interior row of native digits.

After the B₀ substitution and before releasing the final donor, retain everything required on J by keeping the ten bands, all native letters except those inside W of the chosen anchor, the root suffix, O₁[a], T₁[a] and the actual A₁ quotient. All other T₁ readings, openings and the full X₂ suffix are determined. The needed L1 response cells use the columns outside W only. O₁[a] is held even if needed merely for a suffix product. The price of the substitution for T₁[a] and A₁ through this opening is the main issue.

## A mask support condition

Number each of the eight successive blocks of 256 scalar places in a big position by k=0,…,7. In block k use the index set i=16k,…,16k+14. Require the sampled L1 mask m at the anchor to have at least seven nonzero entries among m[127−i] for the union of **any five** of these sets. By StockSampler.laterMask, a failure costs at most

    binom(8,5) Σ_{d<7} binom(75,d) binom(53,31−d) / 2⁹⁸.

Indeed the 98 support bits sample distinct supports and the 31 remaining bits are signs. Pick the first eligible passing anchor. Failures at the twelve choices are independent before first-passing selection, hence their intersection costs less than 2⁻¹⁷⁰. All following estimates are uniform in the chosen passing masks.

## A prediction bound through O₁[a]

Write x for the letters in W of the anchor and e for the exterior letters of its independent native groups. For any nonzero dual of (T₁[a],A₁), its functional on the key P is a copy in each column of

    L x_c = H red(m_expanded x_c),

where H is a 2048-square Hankel matrix and m_expanded places each mask entry at stride 16. The dual change from the **actual** quotient is bijective by hashM.md. Let r be the rank of H. Fix the point. The conditional pair calculation for the hash is now at fixed e and fixed O₁[a], including the contribution from x. The latter is a linear function of x with point-dependent coefficients. Its exterior translation cancels when conditioning, so this pair still averages independently of P. In particular observing P in the retained experiment causes no independent-key assumption conditional on e or the other data.

Use a passing submeasure, defined below, before the collision calculation. For each dual, the averaged mass of two passing copies with identical L-images is at most the probability of predicting the L-image of a single passing first copy from e, the opening contribution and point. Indeed the sum of squares of the conditional passing atoms is at most their maximum. It is enough to predict the images on any subset of columns or a projection of the images. The slice of O₁[a] outside x can be omitted from the predictor by translation. Extend the independent native words to their full 32-bit grids at density below two, once for this first-copy bound. A submeasure of mass m₀ at fixed conditioning uses output-size times its collision mass minus m₀² for the relative squared deviation, so the zero dual cancels just as for a probability measure.

Here are two reserves of independent low digits for smoothing the opening under prediction. In [throughO.py](throughO.py), U takes alternating entries of sorted W, with a chosen parity for each J. Put A=W minus U. There are at least 68 active columns in A and at least 136 in W.

* The general reserve uses U and all h=0,…,15 in each opening coordinate i=0,…,127, whose raw offset is 16i+h. Split the h cube in half along a non-Boolean axis.
* The endpoint reserve uses all W and only h in {2,…,13}. Choose two disjoint axis-parallel four-element subcubes of this set, for instance 4,…,7 and 8,…,11. If one h axis is Boolean, instead choose two disjoint two-element edges in the surviving face avoiding 0,1,14,15. This is possible by pairing the eight vertices on any remaining free bit, since at most two forbidden vertices survive.

In either reserve use only digits at plane (8(256a+c−16768)+floor(i/16)) mod 11 below eight. Expose digits 8 and 9, freezing the whole word when both vanish, otherwise exposing the top and all unused digits as in [terminal/raw.md](../terminal/raw.md). The remaining selected digits are independent. Exterior letters, even of crossing words, are held. At each fixed i the selected letters use different words, since a column increment advances eight planes and the offset within the degree-256 word is fixed at each h. The squared characteristic estimate of raw.md uses mean at most 2^(−22/8) per available position.

For **each** reserve use the two selected sums in the split convolution argument of raw.md. The checker permutes the c axes separately for each J and tests every phase and single Boolean loss. Fixed h bits give only nonzero common factors absorbed in the frequency. The recurrence exponents are at least 301 with no Boolean, 190 with one. Discard two or more Boolean axes, and require for both reserves that the sum of their 256 split divergences is at most one per reserve. Markov, the probability 24/q⁴ of a single Boolean and the density factor two give total discarded mass below 2⁻¹⁶¹. These tests depend only on the point and exposed digits of the independent anchor packet. They are independent of P before conditioning. For a given prediction one can drop the other reserve's test.

At each passing exposure the opening contribution has maximum atom at most exp(1/2) q⁻⁵¹² ≤ 2q⁻⁵¹² by convolution. For the general reserve, the chosen prediction targets use only A. For the endpoint reserve they use only h outside 2,…,13. They are therefore fixed during this smoothing. Sum the bound over all q⁵¹² possible openings o, with the predictor evaluated at each fixed o. This cancels q⁻⁵¹², charging at most a factor of two on the supremum probability of predicting from e alone on the full grid. Together with the initial density this costs at most **four**. This argument uses a maximum over prediction rules, without dividing by a lower bound on any true opening probability.

## Pricing the Hankel duals

For r≥3 use the general reserve. In A at most 16 columns have a top digit for any fixed pivot index. The full-grid pivot argument of [local.md](local.md) gives at least (8·68−2·16)r/3 bits for predicting the active images, since the same r pivots work in every column and fixing nonpivots fixes e. The dual count ≤2q^(2r) of [tile.md](../rank/tile.md) leaves at least 106r bits apart from the factor two.

For r=1,2 the Hankel row space is the space of functionals annihilating the multiples of a homogeneous polynomial of degree r by the kernel proof in tile.md. Over the splitting field it is spanned by evaluations at its projective roots, with a first derivative at a double root. This follows directly by vanishing on multiples and dimension r, using reverse coefficient order at infinity. A root at zero or infinity is called an endpoint here. With endpoints only, the tested coordinates after mask multiplication have h in {0,1,14,15}. Use the endpoint reserve and the standard pivot bound on all W. At most 16 top columns per pivot gives ≥352r bits. There are at most 2q rank-one endpoint forms and ≤2q⁴ rank-two forms.

For the remaining forms use the general reserve. At a non-endpoint root β, the coefficient of the input at 16i+h after reduced mask multiplication and evaluation has the form β^h v_i. Reduction modulo X²⁰⁴⁸+1 gives

    v_(i+1) = β¹⁶ v_i − (β²⁰⁴⁸+1) m[127−i].

The factor at m is nonzero because the two irreducible factors have degree 1024 and β has degree at most two. In each column at least five of the eight blocks have plane below eight. The support test thus ensures at least four i in those blocks with v_i nonzero, as each i covers at most two adjacent pairs.

Use these consequences in one active column.

* At rank one choose four such i and all sixteen h, giving sixteen groups of four nonzero coefficients. At mixed rank two with one endpoint, use only h=1,…,14 for the non-endpoint evaluation. The endpoint evaluation uses h=0 or 15 only, giving at least two additional bits per column by the ordinary pivot estimate. Its letters use wholly different underlying scalar words from h=1,…,14. Solve this equation first, then the non-endpoint equation on the remaining letters.
* At rank two with no endpoints use the eight disjoint pairs of adjacent h beginning at 0,2,…,14. In each pair the available coefficients span dimension two. For a double root choose one i with v_i nonzero and use the two adjacent evaluations with derivative, whose determinant is β^(2h) v_i². For distinct roots, if any i has both v_i nonzero the two consecutive h work by the Vandermonde determinant. Otherwise choose an i for each root. Spanning after scalar extension implies spanning in a base-field row basis, so choose two independent coefficients in each pair.

For each column expose digits 8 and 9 with the same freezing rule as before, now for these selected active low digits. A group is usable if all its w r' selected letters survive, with (w,r')=(4,1) or (1,2) for the scalar or two-dimensional calculation. Survival probability is at least p=(63/64)^(w r'). Distinct groups within a column involve distinct h and hence independent words. For mixed rank the endpoint estimate uses the original pivot count independently of this exposure. All nonselected letters may be fixed in pricing the remaining equations, since the selected surviving letters remain independent and uniform given the exposure.

For k usable groups, the maximum conditional atom is bounded by B(wk)^r', where B(n) is the probability of the central sum for the largest even number ≤n of independent eight-valued letters, and B(0)=1. Indeed omit an odd leftover basis, take absolute Fourier inversion and apply Hölder over the remaining bases of size r'. Each basis changes the frequency by an invertible map, giving the product of identical scalar absolute moments. The even moment equals the central probability by orthogonality and there is no modular wrap. This bound decreases with k.

Column survival data may share words across adjacent columns. Columns of each parity use disjoint words because a step of two advances sixteen planes. Cauchy between parities therefore bounds the probability on all active columns by

    ( E B(wK)^(2r') )^(|A|/2),     K ~ Binomial(n,p),

with n=16,14,8 for the three cases. The mixed case additionally pays 2^(−2|A|). This estimate bounds the maximum prediction probability even with exterior letters prescribed by the prediction rule, by first exposing all its nonpivot data and then averaging the bounds. No independence of adjacent columns was presumed.

The checker sums all estimates, including the factor four and at most 2q^(2r) forms in each remaining class. The averaged relative squared deviation is below 2⁻³⁰⁴. Cauchy gives variation below 2⁻¹⁵³. Drop the passing restrictions, adding the discarded mass, and take T₁[a] and the 2047 actual A₁ words independently uniform through the retained opening and exterior data.

## Final substitution

The A₁ words now enter only the row-29 donor and at most four visible cells in C. Keep those cells by conditioning on their digits, with at most 2^(4·512) values. The pair of conditional copies of the independent A₁ remains independent of the key on all ten setup bands after averaging. Distinct copies differ in a nonzero packed short multiplier, hence in a unit at some setup position of the chosen band. The collision probability for different copies is thus q⁻¹²⁸. The averaged diagonal probability is at most 2^(4·512) q⁻²⁰⁴⁷, giving variation below 2⁻¹⁵⁰⁰⁰. The offset of the donor can depend on all retained data. Including the initial B₀ substitution, discarded masks and exposure failures gives the claimed bound.
