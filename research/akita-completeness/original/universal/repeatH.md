# Removing the H test for every repeated native block

Use [repeatall.md](repeatall.md), with its unchanged directional tests for the T₂ image, the reserve, exterior and C branches. Drop the entire H₀,H₁ test for every case, including the five-cell condition for s=16. The joint additional cost of the argument below is below **2⁻¹⁷⁰**. This change requires no exterior root lift. See [repeatH.py](repeatH.py).

## A D₁ reduction through the repeated root witness

For every nonzero repeated native block and every fixed ordinary query, the D₁ reduction is uniform on affine leaves holding the whole X₁, L1 masks and point, and earlier root readings except on joint mass below **2⁻¹⁸⁵**. This is a marginal before holding the T₁ products. Use the eleven D₁ multipliers supplied by openings of X₁ rows 66 through 76, as in [Stock.openingEarly](../StockSource.lean) and [Stock.foldParts](../StockFold.lean). Each uses 512 extension-coordinate words expanded to 16 degree-256 digit cells, hence two big setup positions. In total these use [132,154) in the setup. The corresponding X₁ rows consist entirely of eleven repeating big slots dₐ of the one common T₀ product t.

Vary the 22 big setup positions with corrections to the eleven residue sums on [0,1408) beyond position 255. This preserves the B₀,D₀ maps. Impose T₀ as one big equation and its response high product as 2047 scalar equations. The first 32 setup slots do not change. Thus all of X₁ is retained. The restrictions are determined by the original input and returned root mask, independently of the actual t. The L1 point and proposal table are independent of t before the observations. Proposal selection does not enter the D₁ formula and need not be retained in pricing this failure.

For a nonzero functional of D₁ with s active degree-128 signs, its pullback on these slots before restrictions is an invertible transform of the projected digit cells on the active signs. With one sign use the logical pairs x±ιy which determine both digits. The count per projected base-field coordinate is 256, or 16 with both signs using ordinary raw digits. The projection has full dimension 22·1024s. Restricting by one big ring equation loses at most 1024s by the paired big-sign argument of [twinB.md](twinB.md). Then charge all 2047 scalar equations. A failure thus allows at most

    2^((8/s)(1024s+2047))

distinct expanded arrays for the fixed functional, since an affine space has determining coordinates of its dimension. These arrays determine all eleven openings by recomposition. The functionals cost at most 2q^(128s) choices.

## A short-digit opening atom

Write E for the field of size Q=q⁴. For the high eight axes, the residue weights modulo eleven give an invertible convolution on E¹¹. Indeed its multiplier polynomial is the product of factors (1−pᵢ)+pᵢY^(2ⁱ). These equal one at Y=1 and cannot vanish on a nontrivial eleventh root because E has no such root. The eleven opening rows have all eleven distinct starting phases. Thus for each j=0,…,127 the eleven E values of the openings determine the eleven low-axis evaluations

    Σ_{h<16} uₕ dₐ[16j+h],    a=0,…,10,

where u is the vector of multilinear weights of the four low axes. The four coordinate words of each E value are used here, without packing.

With the following small exception the four low axes contain a three-dimensional face on which the eight input digits are determined by the weighted sum if all off-face inputs are fixed. First take the pairs of axes (0,1) and (2,3). For either pair its two-axis evaluation on the four digits is noninjective only if a nonzero difference vector in [−7,7]⁴ evaluates to zero. By vertex evaluation this is a nonzero multilinear polynomial. The probability is at most 2·15⁴/Q. The two pair failures are independent.

Given either injective pair, extend by one of the two remaining axes. For each nonzero eight-digit difference at least one of its four-entry slices gives a nonzero value. Its evaluation is therefore a nonzero affine polynomial in the new coordinate. Thus failure of this extension costs at most 15⁸/Q. The two possible extension failures are independent at fixed pair. Sum over the two pair choices, without conditioning on which was first successful. The unused fourth axis always has a nonzero choice of its face weight. The total point exception is bounded by

    (2·15⁴/Q)² + 2(15⁸/Q)².

For such a good point, the openings plus the 11·128·8 off-face digits determine all d, hence t. Since t is uniform on q²⁰⁴⁸ options before the root observations, every prescribed set of eleven openings costs at most 8^(11·128·8)/q²⁰⁴⁸. No independence of arbitrary d digits has been used. Combine with the functional and array count above. The point and rank costs together give the D₁ statement.

## Both formal H maps and the four reductions

Use [pairedh.md](pairedh.md), replacing its D₁ comparison requiring a weak lift by the preceding proof. The root D₀ reduction on its own earlier marginal is zero if its opening multiplier is zero and otherwise uniform by one nonzero short unit. Thus the independent binary-grid prices for the two H branches, with the zero alternative, are unchanged. In particular the greedy proof applies on [32,64) in the presence of the possible single C₁ obstruction. The initial integration of D₁ for pricing these H conditions holds the root data, so requires no independence between the two actual direction maps.

In the s=16 case of repeatall.md the other interior and exterior corrections allow arbitrary changes on these 32 cells respecting H₀,H₁ and at most one fixed scalar equation before the two or four first reductions and the interior T₃ row 9. As there, use the smaller [272,464) high window. Row 9 vanishes on the intermediate and high correction positions. The **joint** rank required for this row and the two first L2 reductions is priced on their binary comparison grid. For the subsequent joint rank with all four first reductions reverse B₃,D₃ first, using the already obtained T₃ comparison, then B₂,D₂, as in [beyond.md](beyond.md). In each price the four T₂ products for row 16, bands 6 through 9, can then be varied on the donor grid given the preceding observations. The binary grids are fixed independently of these fresh letters. The test is made with the actual kernel before observing the corresponding compression values.

For this joint rank, stack the binary equations first, applying pairedh.md to their projection through the two H maps and possible scalar. The same argument with two instead of four binary rows suffices in the earlier test, or use the independent auxiliary two-row extension and project. Next add the row-9 equation on its 32 independent packed radix-16 digit cells. All previous equations in this local test are fixed over this variation. Charge at most 510+1+512=1023 scalar equations directly. With a sign functional the exponent is at least

    4(32·64−1023)−2048 = 2052.

Indeed one may use increments supported on that sign, making the other sign unchanged. This proves the two required joint ranks on their separate earlier marginals. It uses no claim that a corrected single multiplication must be invertible. The pairedh prices including densities and this additional term fit the stated joint allowance.
