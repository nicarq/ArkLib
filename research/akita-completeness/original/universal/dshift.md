# Image comparisons with a dependent root opening

Delete the **entire second independence test** of [nofar](nofar.md) from both its seven marginal comparisons and the [126 simultaneous high products](exterior126.md). Keep exactly these other conditions at the fixed request, ordinary query and returned root proposal.

* T is onto on big slots [640,2560).
* Keep test 2 of [nearjoint](nearjoint.md). On [0,256), after imposing complete formal sums on width-256 chunks of scalar rank ≤2558, every increment extends through [640,2560) preserving T,D,A. The equations are fixed before setup.

The same two exceptional prices hold, below 2⁻¹⁷³ and 2⁻¹⁷⁵ respectively. Here D denotes the **formal** root opening product, P the first 640 big slots and P₀ the first 256. The proof uses P independent of T. It leaves **arbitrary** dependence of D on these observations. This deletes a hypothesis of both image comparisons needed by [broad](broad.md). It does not by itself supply broad's paired opening and phase comparisons. Run [dshift.py](dshift.py) with the checks for nofar, exterior126, nearjoint and twohole.

For a strict example use the 1024 native monomials of value one at columns 640+b in row b and no others. They come from native coefficients 128^((640+b) mod 5) at offset zero in the corresponding groups of five. Take the ordinary Boolean point selecting position 268 and h=0 in [openingEarly](../StockSource.lean). Exactly rows b=700,…,704 have nonzero openings there, of size 128^(b−700) in the first coefficient. In particular the first opening word at b=700 has low digit one. In the formal D product all contributing width-256 chunks have indices from 11·700 through 11·705−1, hence lie entirely in big slots [640,1664). Thus D is nonzero and determined by T. The old independence fails. Both retained tests hold even with no local constraints, since T,D and the root response multipliers vanish on P. All root response coefficients have magnitude at most one.

## The earlier marginals

Apply [near](near.md) with j=e=a=0 and L=2558, using the two hypotheses directly. In particular the 45 T₁ readings have their original comparison, and B₀ can be substituted independently at fixed P₀,T,D,A. After this substitution the failure tests below vary T on its full grid with P₀ and B₀ held. The true D may change with T. Listing a value below means covering an event by a union of necessary conditions indexed by that value on this **earlier** marginal, without conditioning on the value or on any later success.

By [StockFold.suffix](../StockFold.lean), in X₁ row 109 the high D part touches only columns 151,152. The only remaining dependence through D uses its reduction, a vector of 256 field elements. It touches only [184,195) excluding 191. Indeed the first D bits occupy [184.75,188.75), the next D high part [189.4375,190.125), the second D bits [192.125,194.125) and the last D high part [194.46875,194.8125) in big-column units. The setup positions of the D-side compression products are contained in [0,4), since the first uses 32·256 words and the second 32·128. The B side uses the substituted B₀ and P₀. The upper A part still affects only [129,141).

## All 126 high readings

Use precisely the direction spaces and order of exterior126. The late tests already use near with T retained. For the response tests every local offset u used is at least 28. No remaining coefficient there can use the high D part, since floor((64i+u)/3) avoids 151,152 for i=0,…,11. Opening 109 is absent on those positions too. List the reduced D at cost 8192 bits, fixing its remaining effects. Keep the first m eligible donors with m the largest even number available up to ten. The scalar and array counts are unchanged.

For row 6 the nine columns 141,…,149 are consecutive. In each of the ten donors the final selected plane in the last word group is 0,1,2,3 or 10. Whenever the top is unselected at least six more-significant lower digits are fixed outside the selection. Unless all these digits vanish, the sign of the lower block is known, so summing over the allowed top costs exactly one instead of 5/4. As in [first](../terminal/first.md), average this bound over those fixed digits. The bound on the selected letters is uniform in their values and in the fixed top. Thus the cost per group is at most (1+1/(4·8⁶))²⁵⁶ < 2. Use the previous boundary charge for all other rows. The minimum surplus including the D list is 547 bits.

For the large Hankel-rank tests the positions of opening 109 are omitted along with the two openings touched by the varying T group. For the small-rank tests the selected offsets avoid opening 109 and the selected opening rows are all interior. After removal of responses and late products the remaining readings outside the opening targets use the earlier fixed products and openings. None requires D on the indicated directions. Thus both opening prices of exterior126 still apply on P₀,T. The total price stays below 2⁻¹⁷⁵ even with the common enumeration factor 2³⁵ on the new 547-bit surplus.

## Seven groups

First release the 126 readings on the common good measure, retaining the other 174. For every marginal this supplies independent uniforms at those high positions. The remaining high products are rows 12,13 and 16,…,22. Use [nofar's high correction](nofar.md#recovering-b₀-with-high-products-retained) on just those products in the group. Its varying multipliers do not touch row 109. The fixed T section and pulled-back D,A equations use the maps alone. The correction price below 2⁻²¹⁰ is unchanged. The remaining high early and final early and opening arguments use the original P independent of T as in nofar.

In the low Y and response tests of [together](together.md), list all of D at cost at most 511·32 bits in addition to the existing lists. This fixes all compression direction maps and suffix entries involving D. After the losses of nearjoint, the Y test has surplus at least 96010−2·2047−511·32 bits. The subsequent test on the Y grid already holds the actual root readings. The low response calculation has over 5000 bits left. For low row 15 restrict the 26 big positions further by omitting setup positions [0,4). No D-side compression direction survives, and the interior openings 96,…,108 have their original comparison through P₀. The rank is at least (22−14)1024−2558−636−3·128. The four remaining row-15 prices total at most 8·2⁻¹⁷⁸ plus the large-surplus term.

## The two low pairs of row 29

Use the candidate expansion of [group29](group29.md). The D₁ substitution test on [132,218) uses the two early B₁ direction maps from F and interior openings only. F is known from P₀. The D,A restrictions use their original fixed direction maps. After the substitution retain the required first 32 setup slots and early readings as in [row29](row29.md), with T and D allowed to remain dependent. The preliminary product 109 test lists all of D, leaving over 10000 bits. Both final late B₁ estimates use the independent T₁ grid with the earlier root observations retained and are unchanged.

For the A₁ test take the same six donors per group. From the 182 big slots remove the following.

* Remove [2,4), and S={151,152} ∪ ([184,195) minus {191}).
* In each band b<4 remove slot 64b+j whenever a remaining response row i on this band has floor((64i+j)/3) in S.

Thus the D-side root compression directions vanish, T₁[109] and the response used in A₁ have no D-dependent multipliers on these directions, and the other low response coefficients avoid D as well. The variable opening 109 is already excluded from D₁, row 15 and the row-29 consistency positions by group29. The first L1 compression multipliers in the direction tests use the substituted values, with the second layer fixed by the first readings and first two slots. No value of D has to be listed here. The surviving sizes n are 167 and 168 respectively.

Use L(r,f) of nearjoint. The single-donor rank is at least (n−75)r−L(r,0). If any rank is ≥3 use the divisor count through rank 127 of [twohole](twohole.md), then the ordinary projective count, including all six donor choices. At most 16r or 17r pivots respectively need top digits. When all ranks are ≤2 apply the same dichotomy and residue argument as twohole. In rank two the twelve independent spanning groups each have rank ≥79, giving price ≤2 binom(2047,2)(q+1)c₁₂⁷⁹. In rank one use at least 40 pivots. At a finite nonzero point take 32 groups per donor. At zero or infinity use the minimum s of the six occupied class counts. The corresponding joint upper price including density is

    2·2047 c₁₉₂⁴⁰ + 4 Σ_{s=4}^{16} min(1,6 binom(16,s) binom(8s,31)/2⁹⁸) c_{6s}⁴⁰.

This calculation uses the single prospective mask law before selection. Together the A₁ tests cost below 2⁻¹⁷⁹ per group. The two bounded-test errors including the unchanged hash and other prices still total below 2⁻¹⁷⁵ before selection.

Apply the common submeasure construction of together to the remaining marginals, extending them with the independent high products already released. Equivalently, first restrict the original history by all common failure tests, dropping irrelevant indicators only when upper bounding each individual marginal, then trim by the marginal excesses. The arithmetic includes the simultaneous high price once, the four low row-15 tests and the two low-pair errors with factor 1.01. It yields the claimed 2⁻¹⁷³.
