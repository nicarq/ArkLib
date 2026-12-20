# A basis cannot be a maximum projection at one remaining direction

Use `transfer.md` and the same fixed-input honest law. All nine rows are live. The case $m=a$ is excluded. The proof needs the assumption that at least **two interiors** move after the target. The ranks $f,g$ are the moving and frozen interior ranks **before** the target.

Use the [minimum-projection count](../projections/equal.md) with o the actual frozen exterior rank. Choose a sign of largest interior rank a, breaking ties by largest endpoint increment w. The circuit, mark, pair and endpoint comparisons are at z. The strip estimate uses the local label span and the original label marginal, so it still applies. The fixed-row and slack bounds transfer using the frozen sign as in `transfer.md`, since $g+v\le a+w$ for frozen endpoint increment v. The unconditional local cap on a fixed j in `equal.md` uses only that a chosen basis T spans **both** ranks, which still holds. The conditional caps use known spaces on the indicated signs and the unconditional H and o from the frozen sign. This proves every test of `equal.cpp` through its three surviving patterns. We replace the final opposite-rank argument.

Write X for the marked coloops, T for a chosen-sign basis and $C=I\setminus T$. No duplicate class survives. Every member of C is inactive on the opposite sign. On both remaining ranks $|X|=a-1$, so write $T=X\cup\{r\}$. If any j in C varies on the chosen sign, its circuit uses only indices inactive on the opposite sign. Its expansion therefore uses r alone, and r is inactive on the opposite sign. This observation does not assume that every live row varies.

## Rank three

The chosen endpoints have supports of size at most one, with one endpoint per mark. The frozen intersection has dimension at most 25 because $p-o=21$ or 22 and $g+v\le3$. Thus an opposite endpoint gain is impossible. It would add four positions to the 24 of T in the kernel of the projection.

First suppose all four rows of C are fixed on both signs. The frozen slack must be positive, leaving $p-o=22$ and slack at most one. In `basis.py` the function `fixed_three` takes H on X and $p+1$ on r, bounds $r_T$ from labels touching T and applies the whole-row local cap of `equal.md` to C. For $o+1<8$ also take the six-label cap from `transfer.md`. Use all interiors first and endpoints last at $p+1$. All 332,850 choices over 3,170 possible layouts with exterior dimensions fail.

Consequently r is inactive on the opposite sign. The only active opposite interiors are X, and the opposite rank is at least two, so both marks are common coloops. Apply the last rank-three comparison of `equal.md`. For clarity, take a mark i and its chosen endpoint E. If E is independent of i on the opposite sign, use the groups $T\setminus\{i\}$ and $\{i\}$ to add its half. If zero there, use the sibling halves of i and the remaining group. Otherwise E is parallel to i on both signs. The pair comparison with the remaining T held gives the extra half or a local monomial relation on both signs. The former requires 28 positions and the latter contradicts the mark by the strip estimate.

## Rank four

Here $p-o=32$, and the chosen endpoint supports have exactly one larger support. Each of the three marks occurs in precisely one endpoint. Denote by E the endpoint using just one mark i, and by F the other, using the two remaining marks. The endpoints are independent on the chosen sign. The projected lower bound is 36 on both signs and the frozen upper bound is 36. Hence there is no fixed interior on both signs. Every member of C uses r alone. The only active opposite interiors are X. In particular **every** $X\cup\{j\}$ for $j\in I\setminus X$ is a chosen basis.

An opposite endpoint increment would imply the full eight endpoint positions by the last endpoint case of [two_short.md](../deficient/two_short.md). The chosen endpoints are independent before the target. In the monomial case the independent chosen endpoint contributions supply the offset marginal before holding the interiors. The resulting 40 positions exceed the frozen upper bound. Thus both endpoint increments vanish. The chosen rank-four sign must be the frozen one, since otherwise $g\le3$ and $\dim W_-\le35$.

If $f=3$, X consists of opposite coloops too. Test F with T partitioned to separate its two marks and with E in a third group. This covers any missing equation involving F. To test E, if it is independent of i on the opposite sign use $T\setminus\{i\}$, $\{i\}$ and $\{F\}$. If it is zero on the opposite sign, use the two sibling halves of i and $(T\setminus\{i\})\cup\{F\}$. This last group leaves E free since F does not use i on the chosen sign. Otherwise E is parallel to i on both signs. F cannot be a nonzero multiple of i on the opposite sign, since then both other marks could move alone there. Now $T\setminus\{i\}$ and $\{F\}$ each leave i free on both signs. Apply the [two-group pair comparison](../deficient/three_short.md#pair-tests-used-below). The local monomial alternative removes the mark. Every other alternative supplies the full 40 positions, impossible.

If $f=2$, only X can move after the target and every moving-sign basis must contain a moving member. The moving exterior rank is positive and bounded by
$$
           q_* = p+2-36=o-2.
$$
Thus $o\ge3$. Test all $p=o+32$ in `basis.py`. The rank-four test first uses cap p on all interiors outside X and $p+4$ on both endpoints last. Test each mark separately at $p+7$ after all other interiors. Also use each basis $T=X\cup\{j\}$ first, then the other interiors with the simultaneous local cap of `projections/groups.md` and $p+1$, then endpoints. There are 15 possible choices of layout, exterior dimension and X in this relaxed count.

For each possible moving-sign basis $A\subset X$ of size two, put $A\cup(I\setminus X)$ first and everything else second. Use H on A, p on $I\setminus X$ and $p+2$ on every remaining row, endpoints included, since the moving endpoint gain is zero. Put each $i\in A$ first within its group. Charge all exterior slots to o and those of labels avoiding i to $q_*$, by [the moving-anchor test](nearfull.md#two-different-exterior-budgets). All 90 anchor tests fail, excluding the last pattern.

## Verification and cost

Run `basis.py` and `basis_control.py` with the `lateone`, `projections` and `deficient` directories on PYTHONPATH. The first uses the layout of `lateone/rankone.py`. The control rebuilds the layout and label transfer from `projections/projection.py` and `deficient/thin.py`, then reconstructs physical slots and exhausts all crossing and outer-cut choices on each of the 90 deciding anchor tests. Removing the extra exterior cap changes all 90 maxima and permits 30 spurious passes.

The fixed-row spaces and conditional caps use the same choices as `equal.md`, with the earlier frozen restriction priced in `transfer.md`. The two exterior caps use the original family of `lateone/nearfull.md`. Test orders can distinguish the anchor before the other members of its group while imposing unconditional caps on all of them. The fixed-character, monomial, marginal and strip charges are the ones already stated in those notes. All comparisons use the one-proposal law before early selection. These exclusions do not estimate the cost of the remaining cases.
