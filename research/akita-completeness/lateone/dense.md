# A sweep of the hidden labels

Use the [fixed honest proposal](../reverse/README.md#tests-before-observing-the-target) and the low band of [exterior.md](exterior.md). A single sign of post-target rank $r=1$ or 2 suffices to exclude a missed comparison, after the earlier [line tests](../interiors/quotients.md). The other sign is unrestricted. This includes the case in which a maximum joint projection contains exactly as many interiors as an earlier basis. The proof uses the original shared tape and proof size, outside the comparisons and exceptions specified below.

## The available number of pivots

Keep the actual K and the full 64-column band V distinct. Let $p=\max_\sigma\dim L_\sigma$, $Q=\dim(P|_{V^c})$ on the tested sign and $\alpha=p-Q$. Write f for the earlier interior rank on this sign and u for its endpoint increment. Put $b=f+u$. The [endpoint test](../deficient/three_short.md#first-remove-any-endpoint-increment) gives $u\le1$. The interiors span the post rank, so $f\ge r$. Take a size-f interior basis. Its eight positions per row project fully on both signs by [the sibling test](../deficient/two_short.md#the-boundary-case-of-the-sibling-argument). Add the kernel supported on the endpoint addresses.

* At $u=0$, the intersection $P\cap Z_K$ has dimension at least $8f$.
* At $u=1$, the intersection either has at least $8f+8$ dimensions, or it has at least $8f+4$ dimensions and the endpoints have a local monomial relation on this sign. In the latter case the [endpoint pair path](smaller.md#pair-bounds) bounds the joint rank of their T0 labels on either sign by five.

Call this latter case local. Since $\dim(P\cap Z_K)\le\dim(P\cap Z_V)\le\alpha+b$, we have
$$
                \alpha\ge7b-4\mathbf1_{\rm local}.                 \tag{1}
$$

Let C be the set of coloops among **all products** modulo L before K on this sign. Neither endpoint is a coloop. For an interior i in C, two sections moving only i give $Z_{K_i}\subseteq L+\operatorname{span}(B_i)$ by [the two-change test](../twolive/sibling.md#when-the-row-must-stop-moving). If $Z_{K_i}\subseteq L$, repeating this section gives the existing comparison. Otherwise the two spaces $L+Z_{K_i}$ and $L+\operatorname{span}(B_i)$ agree. Thus
$$
             H=L+\sum_{i\in C} Z_{K_i}
              =L+\operatorname{span}(B_i:i\in C).
$$
Enumerate the 128 candidate sets C before reading the label values. The left side is fixed for each such test. Use the equality only on its stated event. Modulo H the nine rows have rank at most b and no coloop. Each member of C is now zero and all earlier dependencies for other members persist.

Hold all exterior labels. Their rank on the T0 sign attaining p is at most $Q+r-1$ by [the exterior sweep](exterior.md#distinct-ends-and-the-first-segment). Sweep the remaining labels by increasing slot start within the band, going **toward** the possible outer partial label. Thus in band zero go from right to left, in band three from left to right, and in the middle bands either order works. Every arrival is at a true label start in this orientation. Crossings to adjacent rows were held with the exterior. Complete labels start at positions 0 through 53 in the new order. At most one label can start at 54 through 63, on the outer endpoint. Fixed data use the same grid with rank zero.

Order the columns of a matrix spanning P with all exterior columns first and then the band in this sweep order. A pivot is a column increasing the column rank. There are at most $\alpha+b$ pivots in the band. Call an arrival a gain if its T0 vector increases the rank over the labels already read. Hold all opposite T0 components as in [one-sign projection](../deficient/one_sign.md). Let h count gains.

## Three pivot rules

The following statements apply on the original law. Rank tests on the fixed T0 vectors determine the gains. Use the prices below for the choices of C and the involved rows.

1. Every gain charges a pivot at every column up to, but excluding, the next cut of any row. Use all nine rows and H. At the arrival the row is dependent on the others modulo H. Normalize its coefficient to one and apply the [interval pivot argument](exterior.md#charging-an-interval-of-columns). This gives all columns of the strip.
2. At a nonpivot column the preceding ten columns contain at most b gains. Indeed the corresponding labels still cover the column and occur in distinct rows. If there are more than b, there is a dependence among their rows modulo H. Take the last arrival in a minimal such dependence. All other participating labels were already held at its arrival and remain unchanged to the indicated column. Rule 1's affine argument applied to just this dependence gives pivots throughout that longer interval, a contradiction.
3. After a gain, if the next cut is inside the band and has no gain, its **first column** is a pivot. The grid widths are one and two. Suppose that first column adds no rank. The entire homogeneous space of relations among H and the nine rows on the previous columns then satisfies it. Since there is no coloop modulo H, there is a relation with every row coefficient nonzero, by avoidance of nine proper subspaces over the large field. Choose one deterministically just after imposing the previous strip, using the space of solutions on those columns alone. It uses the earlier observations and only the first one or two slots of the fresh label. At the proposed nonpivot it forces an affine bijection between the next slot of this label and slot zero of the new arrival, with the other contributions held. This is exactly [the short-entry test](../twolive/projective.md#one-more-unit-at-a-short-entry) with the widths one and two. Both tests use only the indicated first column. They also apply to a known fixed value in the newly arriving row.

In the forward direction the fresh label starts at slot zero. For the reverse direction the first slot is slot ten. It uses eight planes of native group seven. After one slot, slot nine has five fresh planes in group six. After two slots, slot eight has two fresh planes in group five. The first native group of the next arrival is group seven. As in the forward test, the first three groups belong to distinct opposite pairs. For $d=1,2$ let $a=5,2$ respectively denote the number of fresh planes. At scalar rank $t\ge194,73$ respectively of the next label's first group, the bound is $8^{256a}(8^3/q_0)^t$, $q_0=2^{32}-99$. At smaller rank, hold that group and use $(8^{11-a}/q_0)^{256-t}$ on the fresh group. Both estimates are below $2^{-137}$. Specifying any eight consecutive planes leaves at most three unknown planes, including in the reverse direction. All choices of the relation use the chart before this test. The proof does not condition on later success.

Write J for the number of pivots without a gain. From (1), the exterior bound and rule 1,
$$
        h\ge\alpha-r+1\ge 7b-4\mathbf1_{\rm local}-r+1,
        \qquad J\le b+r-1.                                      \tag{2}
$$

## At most four earlier directions

Assume $b\le4$, so $J\le5$. Partition the pivots into maximal consecutive intervals. Each interval ending before column 63 has at most b gains. Otherwise its next column violates rule 2. Indeed an interval of length at least ten already has at least $10-J\ge5>b$ gains in its last ten columns. Each such interval spends at least one pivot without a gain. Its last column cannot have a gain, since the next column would be a pivot by rule 1 or 3. An interval ending at column 63 has at most one gain. Otherwise it contains all ten columns 54 through 63, of which at least nine have no gain. Hence
$$
                    h\le bJ+1\le b(b+r-1)+1 .
$$
This contradicts (2) for $1\le r\le b\le4$ with $r\le2$. In the local case $b\ge r+1$.

## Five or more earlier directions

Use the nine cut residues modulo eleven, extending the grid in both directions. Relative to the terminal outer row, the residues of all rows are $3i$ for $0\le i\le8$, since 256 is three modulo eleven. The endpoints have residues zero and two. In cyclic order the widths between cuts are
$$
                       1,1,1,1,1,1,2,1,2 .
$$
In particular the long blocks of six unit widths have starting residues $-2,-1,0,1,2,3$ and contain both endpoint starts. Each short block is the single unit width between two double widths.

If column 63 is a gain, leave it aside and put $\varepsilon=1$. Otherwise put $\varepsilon=0$. After each remaining run of gains in the **order of grid cuts** there is a cut without a gain. Indeed the late partial, if present, is the only possible gain past 53. Its width to the next cut is one, so it is followed by a cut inside the band unless it was put aside. No gain at 53 or earlier can be adjacent in cut order to a gain at 63.

Let A be the number of gains starting at long-block unit widths, L the number of long blocks they meet, S the number of occupied short blocks, B the number of gains at double widths and t the number of runs. By rules 1 and 3,
$$
          h-\varepsilon=A+S+B,\qquad J\ge B+t.
$$
The second columns of double-width gains and the cuts just after runs are disjoint. Each run meeting j unit blocks needs at least $j-1$ double-width gains. Also a run meeting j long blocks must contain the $j-1$ intervening short blocks. Summing gives
$$
                 L+S\le B+t,\qquad L-S\le t .
$$
Therefore
$$
                     h-\varepsilon\le A-3L+3J .                   \tag{3}
$$

In the local case at most five gains altogether touch the endpoints. Each long block has only four other positions. Hence $A\le4L+5-\varepsilon$. Since $L\le J$, (3) gives $h\le4J+5$, contradicting (2) for $b\ge5$.

In the other case $A\le6L$ and $A\le31$. The first 54 columns meet at most 30 long-block unit widths by periodicity and there is at most one later gain. Thus $A-3L\le15$. If $\varepsilon=1$, the outer start is at 63 and long blocks begin at $61-11j$. Among columns 0 through 53 these blocks have lengths $1,6,6,6,6,4$, giving $A\le29$ and $A-3L\le14$. It follows in both cases that
$$
                          h\le15+3J.
$$
This contradicts (2) for $b\ge5$. These contradictions finish the exclusion.

## Independent check and charges

Run `bash check_dense.sh` in this directory with Lean 4.36, Python 3.10 or later and a C++17 compiler.

[The Lean calculation](Dense.lean) proves the rank inequalities, the bounds given the pivot components or gain runs, and the final contradiction in `AkitaDense.excluded`. `spacing`, `complete` and `fixedLast` check the grid residues and the bounds on long starts through column 53. The assumptions in `Short` and `Long` describe the component counts and the runs above. The affine projections, the derivation of these assumptions from the sweep and the probability comparisons remain written proofs. [Thirteen axiom reports](dense_axioms.log) use only the standard Lean axioms.

[The check](dense.py) computes the scalar costs in both orientations by exact fractions and checks all 24 physical grids against the periodic model. It then tries all eleven possible phases of the outer row. It allows every full start and the possible clipped start, even when the label would be fixed or the band has no outer cut. The state records recent gains, pivots spent without a gain, and, only for the local case at $b\ge5$, gains on the endpoints. At each column allow both decisions about a possible gain. Otherwise spend one pivot if forced by a preceding gain at the previous cut or by more than b gains in the preceding ten columns. The latter test is omitted at $b\ge5$ so the arithmetic is independent of the run count in (3). Keep the maximum gains at each state. [The output](dense.log) lists b, r, the local bit, this maximum, the analytic upper bound and the necessary lower bound from (2).

For the additional slot tests allow 36 block and low-band choices (there are only 24), 512 masks, four sign pairs, 128 coloop sets, two orientations, 64 arrival positions, 512 subsets of participating rows, eleven lengths and eight test types. The candidates are specified by these choices and the indicated earlier labels. A single equation suffices for each deficient projection. The short-entry test discards later conditions before taking the scalar law. The additional cost at $2^{-137}$ per choice is below $2^{-90}$ after the $251/250$ multiplier. The exterior, endpoint, line, sibling, activation and local-pair charges remain those of the cited proofs.
