# The rank-three, five-interior projection is excluded

Use `singleton.md` and `projections/groups.md` with the original target K throughout. The case $n=9,a=3,m=5$ does not survive at zero remaining rank. Combined with the rank-two exclusion in `singleton.md`, every surviving extra projection at nine rows has **exactly** $m=a+1$.

## Simultaneous conditions on projections and bases

The first tests of `groups.py` leave 190 of 1,069 profiles. On each, both interior ranks must be three, by trying every possible basis of a smaller opposite rank inside a projected set of size m. Write $R(A)$ for a list of possible maximal projected sets containing A. Initially keep every size-three basis candidate A passing `known` and each extension passing `extensions`. The invariant is that for either sign, every true basis and each actual maximal projected set containing that basis remain on the list.

Use all of the following necessary tests until the list stops changing.

1. Rows omitted from every retained basis are fixed on both signs and have cap p. Use the unconditional cap of `singleton.md` on each row omitted from every retained extension. Use the same cap $p+1$ for ordinary rows as in `groups.md` if an ordinary set is specified. These are whole-row caps including every crossing.
2. Impose `known` with those fixed and ordinary sets, and `groups.feasible` for the specified nonordinary rows. Also test the whole-row caps simultaneously with endpoints last. For each pair $A,T$ on the list, test a T0 basis extending first through A, then $T\setminus A$, other interiors and finally endpoints. An endpoint duplicate, if present, goes last. Use the same first-touch caps and T0 rank calculation for T as in `groups.md`. On all fragments, simultaneously charge the whole-row caps of step 1. In `combined` the residual number of complete labels in each row must fit both caps after their respective cuts have been paid. Use zero first-touch cap outside T to compute the upper bound on either T0 rank meeting T.
3. For every retained T each nonordinary member of T must be in some retained basis A with $T\in R(A)$. Indeed this member is active on both signs and T spans, so extend it inside T. There must still be some extension of size m. At stability also apply the common-coloop test of `groups.md` in mode zero, now imposing the whole-row caps from step 1 when trying the endpoint duplicate.

The pass without an ordinary set omits assertions using nonordinary rows. It leaves 37 profiles. Trying all possible ordinary sets leaves 14. All of them are in blocks 24 through 28 and bands 0 or 3 with $o<11$.

## Off-target support in those bands

Inside a row, K is exactly the first or last 64 of the 256 columns. Its complement is an interval of 192 columns. An active T0 label in a row has at most o slots outside K by the marginal projection test of `deficient/seven.md`. Hence its exterior fragment, if nonempty, is an initial or a terminal segment of that interval. A whole eleven-slot label missing K entirely is too long, and a cut at a row edge can occur only at the ends of the row. The two exterior segments of length at most ten are disjoint.

Let L and R be the largest active lengths at the two ends across all rows, with zero if none. These letters denote lengths only in this paragraph. Work on the sign where the original T0 projection off K has dimension o. Its image projects onto each of these longest segments by the single-label test. In a row whose allowed exterior lengths are bounded by l and r, the space of differences on the exterior is supported inside those two shorter segments. Its dimension is at most
$$
                       o-\max(L-l,R-r).
$$
Indeed at least the displayed loss is seen on a deleted part of one of the longest projected segments. Use `seven.md` with a superset of the actual support. The result bounds every active fragment in that row by the single-label test and the total exterior cost of any independent label set on either T0 sign by the one-sign test.

Enumerate $0\le L,R\le o$. Remove labels violating those bounds. Recompute l and r for each row from the remaining labels, delete a whole label whenever one of its fragments exceeds the improved bound and repeat. Reject the choice if either required maximum is no longer attainable. None of these operations removes a true active label for the actual pair of maxima. For the remaining choices apply the row-specific exterior budgets above to the full chosen T0 basis on all rows. `tails.py` recomputes the costs from physical labels. It enumerates both boundary choices and each outer cut. For fixed choices it takes complete labels in increasing order of exterior length.

There are 599 surviving pairs of length bounds across the 14 profiles. With these restricted transfers, **none admits a basis inside an extension of size five**.

## Replay

Run `python3 -B larger.py` beside `tails.py` and `singleton.py` with the prior `projections` and `deficient` directories on PYTHONPATH. The script imports the original geometry, basis and projection tests. The support limits use the known-space test on the fixed input's actual support. There is no probability charge per numerical choice of L, R or candidate active labels. The rowwise one-sign choices, priorities, class tests and local equations use the same bounds as `singleton.md`. The scalar and endpoint comparisons retain their earlier prices. This result concerns only the original honest setup and proposal, with no new tape or change in proof size.
