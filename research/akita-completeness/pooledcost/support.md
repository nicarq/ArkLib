# Using the first active column and a root row

The bound in [activation.md](activation.md) improves to **12.349861986** for $\mathbb E[1_{R_2}D]$ under the same ideal law, with no restrictions on the input's active rows or columns. This proof adds the [tail comparison](#the-tail-case) and a count of unused addresses. It retains the same no-merge centered prices and original multiplier. It remains far above the diagnostic target.

## The tail case

Exclude the all-zero table as before. In [the activation argument](activation.md), choose the **first** occupied root column $k$ and its first nonzero response slot on the raw L0 pass. Keep the same charge for cancellation. If the resulting $S_1$ row $c$ is below 32, keep block 12 alone.

Otherwise $6k+5\ge32\cdot256$, so $k\ge1365$. All nonzero root digit columns now lie beyond the first 640 big setup entries. In the one-draw experiment, $T_0$ is independent of those 640 entries. In particular the extra comparisons of [carry/next.md](../carry/next.md), section “Extension using a local rank test on the root,” apply to blocks 0 through 5, 10, 11, 14, and 23 through 28. Their application to a given block only needs that block's observations. We keep block 13 and the earlier block between 19 and 22, and will select extra cells using only the fixed support of the root. Use increasing order to resolve choices.

For each active root row $i$ let $h_i=\lfloor(16768+11i)/256\rfloor$. Its $T_0$ product is marginally uniform by the short-unit argument of [carry/argument.md](../carry/argument.md). For any fixed $u=0,\ldots,10$ the $S_1$ slot at $16768+11i+u$ is nonzero except with probability below $2^{-767}$. It consists of eight consecutive 256-word planes out of eight groups of eleven, by [carry/argument.md](../carry/argument.md), section “From T0 to T1 for every fixed root.” At least one plane is among the first ten in its group. On a grid of $2^{32}$ consecutive centered integers containing the field representatives, its balanced radix-eight digit is uniform because the lower ten planes are a bijection on residues modulo $8^{10}$. Thus vanishing of that plane costs at most $(2^{32}/q)^{256}8^{-256}$. We need at most three specified slots, with no search for a surviving value.

Three types of blocks supply extra comparisons.

* For every $i$ with $h_i\le108$, put the blocks in $23,\ldots,28$ meeting either half of $T_1[h_i]$ into a set $J$. The half starts at $15808+128h_i+64e$ small entries for $e=0,1$. For a chosen block, select its witness $i$ by support. The slot at $u=0$ makes this $S_1$ row nonzero outside the exception above. Given $T_0$ and the independent early coins, the row is fixed because $h_i\le108$. Thus the half of its uniform product used by the block vanishes with probability $q^{-1024}$. For the whole block the linear observations have rank at least 1,024. The ten $T_2$ images are jointly uniform on their good local fibers except for rank mass at most $20q^{64}(33^2/q)^{1024}<2^{-19450}$ per chosen block by [carry/next.md](../carry/next.md).
* When $h_i\le95$, block 14 contains the entire E1 partial of that row. Its source is nonzero by the same slot and the Boolean witness in [activation.md](activation.md), except for the slot loss and $12/q^4$. Given $T_0$ and the early coins it is fixed. Its ten images are jointly uniform.
* A response block is available if for any $i,u$, the position $j=(16768+11i+u)\bmod256$ has $b=\lfloor3j/64\rfloor$ in $0,\ldots,5,10,11$ and $3j\bmod64\le61$. The three planes of $Z_1[j]$ then lie entirely in block $b$. The indicated $S_1$ slot is a unit outside its exception. On the raw L1 draw, fixing the other masks leaves at most one mask making $Z_1[j]=0$, by invertible multiplication and injectivity of the stride-16 embedding. This costs $2^{-129}$ by [foldlaw/argument.md](../foldlaw/argument.md). Every contributing position of the block avoids the nonlinear suffix. Given $T_0$ and the coins, its source is fixed on a local pass, and the ten images are jointly uniform on the nonzero branch. As in [carry/next.md](../carry/next.md), an arbitrary default extends the source outside local passage.

## Extra cells and the remaining layouts

If some $h_i\le95$, take 80 cells from one block of $J$ and 32 from block 14. If instead $|J|\ge2$, use 80 cells from one and 32 from another. Both rules give 112 unsplit cells. If $|J|=1$ and a response block is available, use 80 cells from $J$ and 48 cells in six entire rows of that response block. Among these 128 cells, at least 120 are unsplit. We address the possible split below.

For all remaining layouts $h_i\ge96$ for every active $i$. Block 15 contains E1 partials for $S_1$ rows 96 through 109, then $T_1$ data, by [fifteen/argument.md](../fifteen/argument.md). For an output $a\ge4$ the 32 small entries encoding the E1 partial of row $h_i$ multiply the two big setup entries
$$
       64a+2(h_i-96)+\{0,1\}.
$$
The slot with $u=0$ and the Boolean witness cover vanishing of this partial as above, even for $h_i=109$. The slot is in the $T_0$ portion, before the suffix. Hold the earlier data before the fresh E1 point when doing this zero count.

To see which two-entry sets are free, use the address lists in [fifteen/sparse.md](../fifteen/sparse.md). All active columns are at least 1365, so neither $T_0$ nor the ordinary A0 relation uses the proposed entries. Every active row has $\lfloor11i/8\rfloor\ge640$, so D0 misses them too. Both binary chains end before address 32 at L0. The only remaining L0 reads to exclude are
$$
     B(i)=11(i\bmod128)+\{0,\ldots,10\}.
$$
The consistency data use the ordinary point and masks. An inactive row contributes zero to the root products and E0. Thus varying a pair outside $\bigcup_i B(i)$ preserves $S_1$ and E1. It also preserves $T_1$ since those products use only the first 256 entries. The entire block 15 source is therefore fixed. Since its selected partial is nonzero, one small polynomial at each free pair is a nonzero short multiplier, a unit. Varying its corresponding setup subentry gives every increment in that output. The pairs for distinct outputs are disjoint. This gives their uniform joint law after dropping unrelated stops.

[The support checker](support.py) enumerates the 1,024 possible row indices. For each class it excludes $B(i)$ for **every possible active row of that class together**, including combinations not present in the given root. It chooses outputs which work for every possible $h_i$ in the class.

| Class | Possible indices | Free outputs of block 15 |
|---|---:|---|
| $J=\{27\}$, no available response | 28 | 4, 6, 7, 8, 9 |
| $J=\{28\}$, no available response | 55 | 4, 5, 8, 9 |
| $J$ empty | 11 | 4, 5, 6, 7, 8, 9 |

For the first two cases take the block of $J$ and four of these outputs, giving 112 unsplit cells. In the last class every $h_i=109$ and a response block is always available. Take all 80 of its cells and all 48 cells of the six free outputs. This gives 128 cells of which at least 120 are unsplit.

## Charging only deficits

Use $r$ and $\psi_i$ from [the centered price bound](centered.md). Keep the whole-cell savings of [activation.md](activation.md) for the original blocks. For any unsplit extra cell with cap $l$, use
$$
  \min\left(l,\left\lfloor\psi_i(t)
  -\frac{\max(0,p_i(t)-a_i,\pi_i(t)-c_i-B_i)}{r}\right\rfloor\right).
$$
This works for every assignment to a whole or residual position. The offset $B_i$ remains budgeted on each residual cell. Use total cap $C=1,387,200,000$.

* For $c<32$ use $l=17,340,000$ on each of the 80 cells.
* Otherwise use $5,100,000$ per original cell on 160 cells. In the 112-cell case give each extra cell that same cap. In the 128-cell case choose 120 unsplit cells at $4,760,000$ each. Upper bound their nonnegative deficits by summing the hypothetical unsplit deficits over all 128 cells. This does not assume a distribution after assigning the split position. The true split excess keeps its separate estimate.

In each case the caps sum to $C$. With these savings the endpoint checks of [activation.md](activation.md) still hold. The grid means for all deficits use only the comparison of each group on its own good local fibers. All choices of groups use the fixed support and L0 masks. The [replay](support.log) bounds the selected expected shortfall by 519,910,889 including density. In addition to the old $2^{-76}$ allowance for the original comparisons, charge at most
$$
 1.003291\left(2^{-128}+24/q^4+3q^{-1024}+3\cdot2^{-767}
              +2^{-129}+2\cdot2^{-19450}\right)<2^{-90}
$$
for cancellation at L0 and L1, at most two fresh partial tests on the same point, at most three T1 half activations, three slots and two extra ranks. Use the physical pointwise bound on these exceptions. This gives 12,349,861,986 billionths. Run `python3 -B support.py /path/to/prices.json` beside the two previous scripts. [An independent schedule check](layout.py) recovers the same rows and free outputs from [the physical plan](../witness/input/fp32_dense.aks). [A second arithmetic check](control.py) builds the two histograms as generating-function powers, recovers the two price ratios by forward maxima and counts 5,116 local assignments. The earlier local probability arguments remain hypotheses of this calculation.
