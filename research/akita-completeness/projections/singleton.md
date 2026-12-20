# Nine rows of rank two cannot project four full interiors

Use the honest fixed-input law at zero remaining rank and the notation of `projections/groups.md`. Use the original K throughout. In the nine-row case $(a,m)=(2,4)$ is excluded. In conjunction with the earlier result this gives $m\le3$ at $a=2$.

## A cap before any label is observed

Suppose W fails to project fully on the eight positions of a single interior j on some big sign s. Let A be any interior basis on that sign. The projection can be computed from the T0 values of A in the same way as in `groups.md`. The span of L and A is the whole interior span with L, and adding endpoint rows cannot change the interior projection since they belong to that span enlarged by endpoint addresses only.

Hold the T0 labels touching $A\cup\{j\}$, with no product values. For each candidate A use the candidate projection, and choose one equation if it is deficient. A necessary pullback on j must satisfy this equation when the candidate is correct. If $B_j$ were outside the local T0 space $L_{A\cup\{j\}}$ on both signs, its product would be uniform. The `deficient/halves.md` projected-half estimate covers this with cost below $2^{-3645}$ after the sparse union. Drop all conditions used to justify the candidate before applying the estimate.

It follows that on some sign j belongs to $L_{A\cup\{j\}}$, a space fixed **before reading any T0 value**. Let $r_A$ bound either T0 rank touching A and d be the larger rank of the labels at j modulo those at A. The one-sign test of `deficient/one_sign.md` gives
$$
             11d-b_j(A)\le r_A+d.
$$
Here $b_j(A)$ is the cut loss of `groups.last_cost`. Thus j has the unconditional cap
$$
             r_A+\left\lfloor\frac{r_A+b_j(A)}{10}\right\rfloor .
$$
In particular it applies even to crossings shared with A. For this second use of the one-sign test simply take the independent labels on j before any observations, using the fixed candidate space above. Maximize the cap over the retained bases of the possible failing sign.

## Replay

Run `python3 -B singleton.py` with `projections` and `deficient` on PYTHONPATH. `coarse` leaves 861 profiles and `start` retains nine. In each profile a true maximum T spans the interiors on either sign and hence contains a basis on either. Since no smaller-rank basis admits such an extension, the two ranks agree.

Keep every candidate A admitting some maximal extension by `groups.extensions`. Any row omitted by every retained A is fixed on both signs and has unconditional cap p. Recompute the list with these fixed rows first and iterate. Every true basis survives these necessary tests. A row omitted by every extension of all retained A has deficient singleton projection on at least one sign, since otherwise its singleton would extend to a maximal projection containing a true basis. Apply the preceding cap to each such row, using `touches` to bound the T0 ranks of A by counting labels meeting A first and setting zero cap on later unshared labels.

With these caps and endpoints last, only blocks 27 and 28 in band 0 remain, both with fixed rows 2, 5 and 6. Each of these three rows has cap at most 16. Take them first along with an actual basis A, followed by all other interiors with cap $p+a$ and the endpoints last as in `groups.md`. No candidate A can then reach p.

The observations for j are specified by the block, band, live mask, signs, j and A. Even counting all priorities and one further subset as in `groups.md`, $6\cdot4\cdot512\cdot5^9\cdot9\cdot4\cdot128^2<2^{54}$ choices suffice at $2^{-137}$ each for the one-sign tests and fewer at $2^{-3645}$ for the projected-half comparisons. The other comparisons retain their earlier prices.
