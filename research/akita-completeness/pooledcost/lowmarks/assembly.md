# From groups to a common event

Use the pre-setup bound of proof.md. Layouts and prior comparison costs are those of pooledcost/quotient/reached.md unless specifically strengthened below. All choices between marginal estimates are made from the request and pre-setup choices alone. Thus, although each estimate may use its own observation of the shared tape, the best certified gain per group can be chosen before integrating. Use whole groups for averaged gains. Do not condition a marginal estimate on another comparison working.

On the zero input all these energies vanish by zerorow/README.md. Otherwise choose the least occupied root digit column. At L0 some response digit in that column is nonzero except at raw cost 2^−41 by the sign injection argument of pooledcost/twosides/README.md. Choose r<60 containing one of these digits. If r≠0 then no root digit column below 32 is occupied, since even 6·31+5<256. This useful implication requires choosing the column before the L0 masks.

## Extra F0 high windows

Suppose r≠0 and every active root row has index at least three within its 128-row slice. The 32 big setup slots 0,...,31 are untouched by T0 and by every active B0 product. A B0 row of within-slice index i reads 88 width-256 chunks beginning at 88i, and 88·3·256≥32·2048. Inactive multipliers are zero. Reveal the outside of these slots, which fixes all B0 products and their reductions.

The first y product of moving/history.hpp::chain is a length-128 formal product with 512 native tape chunks occupying just the omitted slots. Its multipliers are the 32 negative bit planes of the eight 256-word B0 reductions in order. The h product from the opening reduction is separate. In an active slice consider words 127 and 255. At least one of all the corresponding negative bits is nonzero except on raw mass at most q^−2+2^−12000<2^−63 by the marginal uniform B0 reduction in pooledcost/twosides/setup.md. This is an estimate on the outside observations and does not assume uniformity of the reductions after that reveal.

On the remaining fibers one y chunk has a nonzero last entry. The 127 high coefficients of the product, at degrees 128,...,254, are jointly uniform by the triangular map in the 127 nonconstant setup coefficients of that chunk. Degree 255 is zero. This calculation ignores restrictions on dependent outputs such as A0, other compressions and T1. The high part starts in S1 at column 188, scalar offset 1536 in row 109, since 50688+65536+8192 = 60·2048+1536 after the start of column 128. Four width-128 lower planes fill the rest of that column. The remaining seven planes start at column 189 and include the top plane.

Apply pooledcost/quotient/direct.md, Partial B0 windows, with these widths. For w=4,7 let t=0,1 respectively. Use n=8w−7 consecutive shifts whose eight times lie entirely in the chosen planes. The starts of these time intervals within the big slots are 96 and 0. Here each plane uses eight times per lane. Use density (2^32/q)^127. For J active lanes the same injection argument, retaining J−1 lanes avoiding lane 15, gives

    (1+(19/25)^(J−1))^(8(w−t)) · (1+(91/100)^(J−1))^(8t).

The J=1 case allows 2^(8w). For labels divisible by four the only holes are one terminal position in each plane. Allow 2^w. The outside complement of the chosen shifts is fixed before taking the squared inner characteristic average, so unrelated parts of either slot may depend on this same tape. high.py uses the original lane telescoping, colex completion factor and first centered moment weights, adding the failure mass times 14336. The resulting gains at groups 52 and 55 are 8321 and 9419. This covers every k, including both halves of 52.

## Enumeration

For all shapes use the T0, T1, E1, F0 bit, B0 quotient and carried-middle gains of pooledcost/quotient/reached.md. Include its early B1, late T1, E1 row 109 and A1 high corrections, retaining the same two separate bad-event costs. Use 4236 at ordinary groups and 6042 at both Q1 groups by consistency.md. Assign the last half of otherwise uncovered group 52 its individual gain 3624. At group 24 use 4236 for the same fixed-multiplier B1 argument when the smallest active root row is at least 384. All T0 slots then start at S1 row 82 or later. This mark is weaker than the live estimate.

For eight active slices use the old doubled-residue test and a representative from slice two. For one through seven slices choose the least active root row i. If it is the only one, use two established estimates from reached.md, Covering the minimizing cases.

- When all eleven T0 slots occupy one row in the range 55 through 81, apply the argument for B1 group two at that row instead of the particular row 69. The source after observing T0 is fixed and the one varying row contains all eleven slots. One big pivot would recover all eleven slots, so the same exceptional mass and subsequent component count apply verbatim. Its row number does not enter the bound or the range 1≤R≤27. Use 9519 at group 24.
- If the first half of group 52 still has no mark, use the old first-compression high coefficient argument for 2309 on its eight sites. The weighted average with the last eight is at least 2966. These two estimates can also be applied separately from the additional F0 windows.

If multiple root rows are active, use any second row j>i and add its own T0, E1, T1, B0 quotient and bit coverage. When some other active row starts within the first three rows of any slice, choose such a j. Otherwise any second row works. This choice guarantees that if r≠0 and both i and j have within-slice indices at least three, the extra high-window proof is applicable. Omit the extra high mark when it is unavailable.

finalscan.py maximizes the certified gains at each group. It first runs the prior generator of layouts in stronger.py with a local scoring function. For the second-row test scan.py uses the bit sets of candidate.py. Prefixes whose first estimate already exceeds the running minimum need no further improvement. rescan.py independently computes the group array, using the direct addresses, width intersections and prior moment costs. It compares against a fixed threshold and replays all candidate second rows for the remaining cases. There are 122880 first placements for fewer than eight slices and 103920 for eight slices. The two calculations give minimum gain B=7133696. The minimizing abstract tuple uses two marked rows i=97, j=103 and r=5. There is no assertion that this placement occurs under the honest law.

## Selection

Use the early bad masses from reached.md,

    e = 2^−41 + 2 C(64,3)/2^35,
    a = 1441·1442/(2·2^29)+2^−25.

The first includes the choice of the least occupied column and the two J3,J4 exceptions. Only the three A1 groups depend on the second event, costing at most 16(3582+4204+4205)=191856 when dropped. Consequently the raw sum is at most

    1024·14336 − B + e B + 191856 a ≤ 7546757.

For the selected earlier values use the true setup-independent L0 coefficient pass probability to normalize a single passing proposal. This dominates the reached value measure. The early exceptions pay the inverse lower bound on that probability. Apply the L1 factor on the entire nonnegative energy and continue to a single raw L2 mask. With p0=1−32792826/10^10 and p1=1−15/10^10 this gives

    [1024·14336 − B + (e B + 191856 a)/p0]/p1 ≤ 7546758.

With the [sharper selection constants](../guards.md), use p0=1−525779/10⁹ and p1=1−17272/10¹⁴. The bound becomes **7546757** for the selected value as well. [LowParity.selected](../pool/modules/LowParity.lean) proves this implication given the conditional gains and the two loss bounds. No estimate uses the probability conditional on reaching L2. All the upper estimates remain true after inserting a multiplier between zero and one on the left, including the indicator of an arbitrary event under the original law.
