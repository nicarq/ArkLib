# Separate power bounds for the middle response or for both lower digits

Use any fixed input and ordinary query in [Challenge](../Challenge.lean) and the fresh law of [outputlaw](outputlaw.md). The result below needs no extra rank, support or independence hypothesis. A sufficient **remaining** bound for stage three is

    Pr_fresh[three successes and no line passes] ≤ .98·2⁻¹³⁶.

Any nonempty selection of the lines, including just one, works. Each line has two tests. On width N=2 the first is a scalar statistic of all 1024 middle energies M. On N=4 it is a scalar statistic of all 2048 low and middle energies D and M together. No spatial arrangement of these entries occurs in either test. The second test uses a residual score that can still depend on the input, X₂, the unremoved T₂ images and, only for N=2, the low energies. For N=4 this whole residual is known **before the L2 masks**. The success indicators still use the real masks and responses. Neither test has been proved to pass with the required probability.

## The tests

Use [columns](../columns.md), so D and M are packed cell energies separately, with weights 1,2,2,2 repeated. For one line let V range over the specified list of length 512N. Put c=k·10^(−4d). The line passes when

    mean_V (V−h)₊ᵈ ≤ uᵈ,
    residual ≤ 39/40 − c·N·(41/40)·(N+1/20)^(d−1)·uᵈ.

Here n is the number of omitted T₂ images. The last two columns are optional diagnostics on 142 saved records, maxima rounded up. The power column takes the d-th root.

| n | N | d | k | h | u | residual | power |
|---:|---:|---:|---:|---:|---:|---:|---:|
|126|2|2|10|4800|960|.585298|321|
|126|4|2|11|5000|450|.600330|206|
|126|2|4|16|4800|1700|.728042|500|
|126|4|4|8|4750|950|.787057|513|
|90|2|2|8|4800|1100|.560512|321|
|90|2|4|8|4800|2000|.736013|500|
|90|4|4|4|4500|1275|.675188|674|
|0|2|2|5|4800|1500|.492177|321|
|0|2|4|4|4800|2200|.806279|500|
|0|4|3|4|5000|910|.769151|298|

For example, the two square tests with 126 images removed use root mean square allowances of 960 for the middle part alone and 450 for both parts together. The residual limits are different.

## Charging a fraction of middle excess to the adjacent column

Use the simultaneous [tilegram](tilegram.md) ceilings Q(S), H(S) from the pre-draw X₂. For each tile of eight physical X₃ columns and each subset S these respectively bound the weighted sum of squared response coefficients and the packed high energy of the pairs whose high planes land in S. An empty set contributes zero. Each of the 64·255 nonempty cases has exclusion ≤2⁻¹⁶¹. All statements about the actual response below are on admission outside this common exclusion.

For one pair let m and a be its total packed middle and high energies. Define r=floor((m−2h)₊/40) and a′=(a−r)₊. Charge the extra r in the **high** column. The middle pair m is in the preceding column modulo 512. In particular, no alignment between the D and M cells or any cardinalities of active cells is assumed.

For each admitted integer z denote its middle and high digits by y and b. [setscharge.py](setscharge.py) exhaustively verifies

    A z² + B y² + C ≥ L b²,     0≤40B≤L

for these (A,B,C,L), obtained by lower supporting planes on the digit values on the finite set of admitted triples.

    ( 9,  5632, 17856,  412672)
    ( 7,  6144, 11840,  347136)
    (39, 38400, 84032, 1989632)
    (33, 39936, 71104, 1750528)

With q₀ the actual weighted raw square of the pair this gives

    a′ ≤ (A q₀ + 2hB + 448C + L)/L.

Indeed the extra middle term is covered by r+1, and the right side is nonnegative. Thus Σ_S a′ is at most the minimum of H(S) and the four bounds

    floor((A Q(S) + |S|(2hB+448C+L))/L).

Write K(S) for that minimum. In units of 50 round each a′ upward. The rounded sum is at most R(S)=floor((K(S)+49|S|)/50).

## Replacing the selected response energies

At each physical column let v be the sum of its N selected energies and the integer r from the pair sending its high plane there. Then v≤14336N+717. Since a≤a′+r, we can bound the response using a′ plus v and the two actual D values if N=2.

In [tier174](tier174.md) take the first seven groups for n=90 and first thirteen for n=126. Use their respective tilt fees 154 Σ_g 1/t_g and the usual local recursion. For n=0 use the unconditional table U of [spectralbill](spectralbill.md) and fee zero. For the appropriate table P on one physical column, in units of its value rather than the integer scale, replace P(y) by

    F(y) = max_j [ P(y+j) − c(50j−49−Nh)₊ᵈ ],

where j runs from zero through ceil((14336N+717)/50). Round the subtracted term down in the table units. This is nondecreasing. The actual price is bounded by the new one plus c(v−Nh)₊ᵈ because j=ceil(v/50) is allowed and 50j−49≤v.

At a column, (v−Nh)₊ is at most the sum of the N positive excesses plus 1/40 times the two positive middle excesses from the preceding column. Weighted Jensen on the d-th power costs (N+1/20)^(d−1). Every selected cell occurs once with weight one, and each middle cell once more with weight 1/40. After summing and dividing by 512, the correction is at most the term subtracted in the residual test. This proof allows any permutation of the selected energies in the first test. It requires no conditioning on a small value of that test.

## Combining the high subsets and opening budget

Start each column with the residual energy outside the n primary indices, opening and omitted response cells. Include the usual binary cap, and the unmodified D pair when N=2. No secondary images are used. For an opening take zero on a zero row, the histogram bound of [vectorprice](vectorprice.md) on a certified row, [rawsix](rawsix.md) on its applicable rows otherwise, or the cap 14336 per plane. In the rawsix case simply add 50R({i}) in column i to the base and apply [sorttile](sorttile.md) with F and the rawsix table. In the last case put the opening cap in the base.

For all other cases round each base upward in units of 50 to get yᵢ. Write mᵢ=R({i}). For a certified opening take the cost options (s,t) and budget B of vectorprice.cap(1,0). A column has rounded opening energy ≤t at its particular cost s, with the sum of costs ≤B. In the absence of a certified opening here take just (0,0) and B=0. For any nonnegative rational λ form

    fᵢ(j)=max_{s,t} (F(yᵢ+j+t)−λs),   0≤j≤mᵢ.

Pay λB once for the tile. Take any nonnegative slope lᵢ, using the rounded end-to-end secant in the checker, and add Σᵢ max_j(fᵢ(j)−lᵢj). Sort the columns by nonincreasing slope l₁,…,l₈. With l₉=0 and Sᵢ the prefix of length i, add

    Σᵢ (lᵢ−lᵢ₊₁) R(Sᵢ).

This bounds the sum of the eight linear terms by expanding it into weighted prefix sums. Neither concavity nor monotonicity of the subset ceilings is required. All choices are valid simultaneously. Sum the 64 tile costs and the tilt fee and divide by 512 to obtain the residual.

The checker tries three λ choices on certified tiles. In the opening-only optimization, add jᵢ=min(mᵢ,a) to yᵢ, for a equal to zero, floor(R(all)/8) or max mᵢ. Merge the upper-chain slopes and use the slope at budget exhaustion, or zero for unused budget. In each case the actual maximization for fᵢ still covers every j. A concave majorant through retained vertices preserves a linear maximum over its original finite list. The integer ordering and bisection on slopes use the same denominator bound as vectorprice. The checker scales fᵢ by the denominator of λ, rounds the nonnegative secant up, and rounds up after dividing the tile sum by that denominator.

## Event accounting and replay

Use [Stock.draw_bound](../DrawLaw.lean) with the passing disjunction and the exact tests with true response, opening and residual values. The high ceilings and openings together cost less than .004·2⁻¹³⁶. Indeed 64·255·2⁻¹⁶¹ is below 2⁻¹⁴⁷. The remaining two terms are the certified opening cost for 256 events in vectorprice and 2⁻¹⁴⁶ for rawsix. The two primary lists use the same cutoffs as tier174 and one penalty tail per list. The covered price is below 2⁻¹⁴³ by

    59·2⁻¹⁴⁹ + 2·2⁻³¹⁹ + 3.003(1200·2⁻¹⁶⁰ + 2⁻¹⁵¹ + 2·2⁻¹⁵⁴) + 2⁻¹⁴⁸ < 2⁻¹⁴³.

There is no union over the scalar tests because their implications share these exact tests. Now .98+.004+1/128<.992. One may instead pay separately for failure of the scalar and residual inequalities for any one line, with the same total allowance.

Run the checks of the linked estimates and [setscharge.py](setscharge.py). For the optional saved diagnostic pass the v1 tilegram JSONL as its only argument. Each row holds the input path, physical energies, opening tables, Q and H. For each of the 64 tiles both arrays use 256 masks, with bit i selecting physical column 8z+i. The checker reads L2_n0_z.i32 next to the input and checks every subset raw-square and high-energy ceiling. It compares the scalar statistics and residuals with their exact rational thresholds and changes omitted cells to test the score. All ten lines passed both tests for all 142 records. The parameters were tuned with saved records. This does not prove the fresh-law probability estimate.
