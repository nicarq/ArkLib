# A full joint late T₁ grid with deficient native readings

Fix the coefficient table, ordinary query and returned root tuple before the ideal setup. This is a sufficient test on these data for the full conclusion of complete.md, with its original **2⁻¹⁸²** price. In particular the entire 45-product grid, and not only individual columns, is available while retaining all the other S₂ entries before L2 selection. Use the same comparison as complete.md for A₁ and the two late formal B₁ readings. The first 65 products can be dependent or zero. The native matrix M need not have full row rank. For example the conditions can use a distinguished set of **461** native rows for arbitrary fixed-product multipliers, or **208** with a fixed projection test on those multipliers, and allow dependence among all the other rows. No row of M is required to have sparse support or a prescribed value. Run disjoint.py with the scripts of complete.md.

## Sufficient tests

Use big slots of degree D=2048 as in suffix.md. For a list of positions W in S₁ row t define

    G(t,W) = {floor((256t−16768+c)/11) : c in W}.

Use only positions in the raw segment for this definition. Say that a set of native indices is isolated if its M rows are independent modulo all remaining M rows, on each of the two signs. Equivalently its T₀ products have the independent uniform law jointly and independently of all other T₀ products. Indeed the two rank tests give precisely that the kernel of the other rows maps onto them on each sign. It suffices that the union of the required isolated sets is isolated. One can also use the local conditions at the end.

1. Require that the attainable changes to (T₀, upper root product with z₀) on the whole tape are also attainable on the far tail [1408,2560). This is the weak lift without its requirement that T₀ be onto.
2. Choose 35 big positions A in [640,1408). Require the rows with indices floor((1408i+c)/11), i=0,…,7 and c∈A, to be jointly independent on both signs. No isolation from the other native rows is needed here.
3. For t=65,109,66 use the respective windows of suffix.py and require G(t,window(t)) isolated.
4. For the remaining 42 interior products t=67,…,108 use the common pool

       C = [32,129) ∪ [220,254).

   Use either of the following tests. Here F denotes the 65 fixed reduced product maps on the first 256 setup slots. Their multipliers are known before sampling the tape.

   * **Separate windows.** Pick 81+i positions of C at t=67+i. Require the corresponding native indices isolated. Any subset of this size works.
   * **Common reserves.** On each sign σ take 16 positions Rσ of C and 42 additional distinct positions j(σ,t) of C. Require joint projection to all 58 of these positions from the kernel of F restricted to C, on this sign. Such choices always exist if made without regard to native indices, since 131−65=66. Require G(t,Rσ ∪ {j(σ,t)}) isolated for every t and each σ. The two signs may use different slots.

With A=[704,739), the first three windows and root test use 73 native indices altogether. By filling each separate window from the native indices with most slots, disjoint.py finds a total of 461. Alternatively taking Rσ=[32,48) and j(σ,t)=48+t−67 for both signs yields 208, subject to the stated projection test. For these counts it suffices for the listed rows to be isolated, including the rows of test 2 for convenience. If only the common reserve [32,48) is known freely projected modulo F on both signs, choose the 42 further pivots separately on each sign. This uses at most 173+84 indices. These are counts of rows under tests, not probabilities under a distribution on the request. The remaining rows may for instance be arbitrary copies of each other provided the stated independence and lift tests hold. No consequence for the separate T₂ or norm tests follows from these counts alone.

## Root correction

On A the eight formal B₀ products use disjoint raw T₀ digits at the indicated eight translates. The joint field-word law before imposing any test is uniform there by test 2, with complete digit-grid density below two. As in suffix.md, preserve D₀ by imposing its 511 scalar equations on this subspace of increments. Correct T₀ and the root high product through the far tail by test 1. For a dual of joint Hankel rank r use the width-256 shortening estimate of complete.md for r<128, and the scalar constraint loss otherwise. The rank on the tested digits is at least

    8·35r − floor(511r/256)   if r<128,
    8·35r − 511               otherwise.

The joint Hankel column test uses the same common homogeneous kernel form as rank/tile.md, including at infinity. There are at most 2q^(9r) choices, also valid at rank 256. Two bits per pivot leave at least 270 bits before that factor two and the grid density, at every rank. The actual root correction and replacement of the B₀ values thus apply. The unrestricted setup prefix through 1407 is independent of T₀ and the attainable root high reading by test 1, via uniform affine counting. In particular the earlier joint marginal used to fix the first 32 big slots, D₀ and F is independent of T₀. The actual high quotient can still vary with T₀. As before, it is avoided in the rank tests.

## Non-anchor products

Use complete.md's order 65,109,67,…,108,66 and its preliminary observations, including formal D₁ and the two early formal B₁ maps. The preliminary scalar bound is d=2044. For 65 and 109 test 3 allows exactly the earlier raw variations: take the width-256 groups meeting the chosen slots, fix all other T₀ words and vary these freely. No other raw group must have full entropy. The original windows exclude all varying coefficients of D₁ and avoid any dependence of the earlier multipliers on the varying digits. This gives the original >16000-bit net per dual class.

On C the D₁ multiplier uses only openings of fixed t≤64, or padding, since each opening occupies two big slots. No root high term occurs in a preceding ring equation on C. The raw width-256 groups touching these slots are internal to their own t. This is why C excludes 129,…,219. As in complete.md the earlier formal B₁ maps can use the F values from the independent prefix marginal. All rank tests here concern actual maps with their multipliers. Values of the earlier raw products need not be held fixed when estimating the probability of a rank failure.

For a test of t=67+i, before imposing d scalar equations we need on each sign a freely projected set of 14 positions after all preceding reduced big products, such that the groups meeting both sets in t are available for independent digit variation. The positions must be chosen without using the fresh digits.

With separate windows restrict all changes to the indicated 81+i positions. There are 67+i preceding reduced ring equations, leaving 14 positions on either sign by elimination. The required digit law follows from isolation and the internal groups.

With common reserves, first test on each sign that all 42 products (as ring equations) can be adjusted independently on the F kernel with the 16 reserve positions zero, using directions supported on C. Choose 42 sections projecting to the unit vectors on the 42 designated positions and vanishing on the reserves. On these sections take the 42 by 42 multiplier matrix of the raw products. Test its leading minors in increasing order. At a step with the preceding minor nonzero, singularity prescribes the projected digit slot at its designated position: its coefficient in this determinant is the preceding minor, since it enters just the diagonal position. The other raw digits can all be fixed for this counting argument. The designated native rows are isolated, so the field words in the width-256 groups meeting that slot can first be put on the complete grid at density below two. Specifying this sign coordinate prescribes the whole short slot by the paired-coefficient argument of ten.md. Counting all nonpivot digits, including the top lifts, gives at least 4096 bits before density, as in smallrank.md. This bounds the joint probability of first failure at the step. A union over the two signs and 42 steps suffices.

Consequently before t the preceding interior products can be corrected freely while leaving all 16 reserve positions fixed, on the F kernel. Only the preceding minors are used for this inference, so the chosen correction need not see the tested digits. Apply the two further equations for 65 and 109, which cost at most two sign dimensions. This leaves a freely projected subset of 14 of the 16 reserve positions. Isolation of the designated native rows supplies the required variation for either or both signs. The two subsets can differ.

## Digit prices on these positions

On a sign choose a linear section of the 14 free positions. For a dual on this sign alone, restriction to this section and the preliminary scalar kernel yields at least 14·1024−d independent scalar equations on the projected multiplier values of these positions alone. Indeed multiplication paired with the nonzero dual is a perfect field pairing. Selecting projected scalar pivots prescribes both raw digits of each projected coordinate by injectivity, as in ten.md. With ≤256·14 top digits the net bit price, after the one-sign dual count, is at least

    floor((16(14·1024−d)−2·256·14)/3)−32768 ≥ 30000.

If the dual is supported on both signs take the direct sum of the two sections before intersecting with the preliminary scalar kernel. The ranks add on the raw coordinates in the union of the two 14-position sets, since in a common slot the two sign projections are independent linear maps on the full scalar coordinate space. Thus there are ≥14·2048−d ordinary scalar pivots, including at most 28·256 top digits. Using complete.md's digit price now gives

    floor((8(14·2048−d)−2·256·28)/3)−65536 = 693.

Both counts are simultaneous pivot counts on the digit grid, including when unchosen digits are in the same underlying word. All unselected digits may be specified in a counting proof, not asserted to be independent after conditioning on the selected top digits. The complete grid costs less than two. The rank estimates apply before imposing any success indicators and are summed over the 42 steps.

## Finishing

Use test 3 at t=66. All width-256 groups of the anchor window can be varied while fixing every other T₀ word. No argument in the A₁ calculation of complete.md requires any randomness in those other words: they supply fixed coefficients on the chosen directions. Apply that calculation with its full <2⁻¹⁸³ cost including prospective L1 union. Finally the late B₁ proof uses the released T₁ products, so requires no assumption on the native readings. The total in disjoint.py is below 2⁻¹⁸². All of complete.md's retained observables and passage conventions are unchanged. In particular D₁ is preserved, not replaced by independent values here.

## Optional local relaxations

Isolation was used only for the named groups of fresh field words. For a particular rank test one may require only that these groups are jointly freely adjustable while holding the T₀ words used in the other coefficients of that test. Such an implication is an ordinary scalar rank increment on the original native map. For instance in a separate-window step in C one needs only the earlier raw multipliers at those positions and the other digits of the same row at those positions. The D₁ coefficients there are fixed and 109's high term is avoided. Thus it suffices at that step that the touched native rows be independent modulo native rows feeding the earlier multipliers at those same positions, with no need to preserve any other native rows. Within a selected native row take all relevant width-256 groups together. The earlier independence of the fixed prefix and the substituted B₀ readings must still be used in this relaxation. A local full-rank conclusion does not allow replacing the remaining T₀ entries in any later probability calculation.
