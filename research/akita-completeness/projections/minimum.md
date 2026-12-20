# When only a basis projects fully

At zero remaining rank in a [T1 window](../reverse/README.md#tests-before-observing-the-target), a missed comparison requires **nine live rows**. Let $a$ be the larger interior rank modulo L before revealing the target. We must have
$$
       2\le a\le4,\qquad a\le m\le\min(5,a+2),
$$
where $m$ is the largest number of interiors whose target coordinates have full projection on both signs together. This is a necessary condition for a miss on the fixed-input honest law. It gives no estimate of the probability of the remaining cases.

[The earlier count](../deficient/three_short.md) leaves eight or nine live rows and $1\le a\le h-3$, where h counts live interiors. [The larger projections](groups.md) give the upper bound on m and reduce eight live rows or $a=1$ to $m=a$. We exclude those last profiles here. The endpoint count is $e=n-h$ and $k=8h+4e$. Use the original $K$, $P_s$, $W_s=P_s\cap Z_K$, $p$, $o$ and $H=k+o$ from the larger-projection calculation.

## Every choice of basis must pass

Take a sign of rank a and any basis T of its interior rows modulo L. By the [sibling argument](../deficient/two_short.md) both W spaces project onto all $8a$ addresses of T. The set T already spans the interiors on both signs. Adding any one other interior must fail to give full projection on at least one sign.

The [circuit argument](../deficient/thin.md#circuits-if-the-conclusion-fails) applies without the restriction to nullity two. For clarity, take any circuit, extend it with one element deleted to a basis and restore that element. The single relation is the circuit. The [one-relation test](../deficient/two_short.md#the-unique-interior-dependence) leaves just the following possibilities.

* A loop is fixed on both signs.
* A circuit of size at least two can consist entirely of rows inactive on the opposite sign.
* Otherwise the circuit is a pair of rows active on both signs, parallel on both, with the [local monomial relation](../deficient/monomial_graph.md#when-the-local-offset-test-fails).

A member of the last type of pair can appear only in such pairs. Each resulting class has exactly one representative in T. Let D consist of the other members, and put $C=I\setminus(T\cup D)$ for the set of remaining live interiors. Every member of C is inactive on the opposite sign. The representative of a duplicate class can be exchanged with any of its members in D, reversing which one is a duplicate. If $j\in C$ is nonzero on the chosen sign its expansion in T is supported on rows inactive on the opposite sign. Exchanging j for any supported i therefore leaves D unchanged, and i has the unconditional cap p.

## Slot bounds

Every label is a T0 image index. Use the [one-sign projection](../deficient/one_sign.md) on independent labels chosen by index. A label contributes eleven slots apart from cuts. Use the cap H and exterior cap o on every row of the full chosen label basis. These caps also bound the number of independent labels touching any chosen subset, since one may take that subset first. Write $r_T$ for the resulting upper bound on either T0 rank touching T, truncated at p. Write $b_j(S)$ for the sum of missing lengths of boundary fragments in row j, omitting a cut whose other row is already in S. The bound allows every possible boundary even if its outside cost would be too large.

With T first, then all remaining interiors, each remaining interior j has a cap on newly touched slots of
$$
 \min\left(p+1, r_T+a+\left\lfloor\frac{r_T+a+b_j(T)}{10}\right\rfloor\right).
$$
Use the [simultaneous cap](groups.md#a-simultaneous-cap-after-a-projected-set) on the **original** K. The $p+1$ follows from inactivity on one sign or the local relation after the representative. Each member of D has the stronger conditional cap
$$
 t+1+\lfloor(t+21)/10\rfloor,\qquad t=\lfloor(H+20)/11\rfloor .
$$
Each member of C has cap p on its entire row, including crossings with T.

Use endpoints last. On the chosen sign let u be the endpoint increment. As in [the endpoint restrictions](../deficient/thin.md#endpoint-restrictions), $u\le1$. A positive increment requires both endpoints. Each endpoint after the interiors has cap $p+a+5u$.

## Fixed rows still impose a constraint

Let F be any set of live interiors fixed on both signs. Delete their coordinates to obtain V. During the rank test at z their digits are fixed. Thus the necessary pullback lies in an affine translate with direction $P_s\cap Z_V$. The [fixed-row argument](../deficient/three_short.md#starting-projection) still gives full projection onto T. The same translate works for the endpoint tests. No constraint using this translate is imposed at the smaller observation used for $r_T$.

The table gives the extra number c of projected endpoint halves certified by the chosen sign and an upper bound on the number of coloops lacking unconditional cap $p+1$. A coloop is an interior free on this sign given all other interiors. Count the supports of endpoint expansions in T when $u=0$.

| Case | $u$ | $c$ | Maximum |
|---|---:|---:|---:|
| Each support has size at most one | 0 | 0 | $e$ |
| Larger support, with just one such endpoint or proportional expansions | 0 | 1 | $e+1$ |
| Both supports have size at least two and are independent | 0 | 2 | 4 |
| Positive increment | 1 | 1 | 1 |

The table uses [the coloop and lift tests](../deficient/thin.md#endpoint-restrictions). With two proportional expansions use just the first endpoint projection. With increment one use four endpoint positions in the kernel of projection onto T. The table applies with F deleted because all its terms use only T and the endpoints, or require actual lifts of the same rows. In particular
$$
 \dim(P_s\cap Z_V)\ge 8a+4c,\qquad
 \delta=p-o-7a-4c+u\ge0.
$$
For the second inequality use the chosen sign, with $\dim P_s\le p+a+u$ and exterior rank at least o.

If F is nonempty we can require $\delta\ge1$. Otherwise $W_s=P_s\cap Z_V$ on the chosen sign. Every necessary pullback would vanish on every slot of F on that sign. Test one half of one live row in F. Its own [local half marginal](../shifts/argument.md#which-rows-are-active) and the [projected-half estimate](../deficient/halves.md) exclude this after the sparse union. Use that marginal before choosing the fixed-row event, including for a boundary row.

There is a further unconditional cap if $o+\delta<8$. For $j\in F$,
$$
 \dim(P_s|_{K_j}) \le \dim P_s-\dim(P_s\cap Z_V)\le o+\delta .
$$
A candidate space for this restriction needs only L and the entries on $K_j$ of T and u additional basis rows. These are eight consecutive positions in each row, meeting at most two labels apiece. The endpoint basis index if needed is treated by a finite union. Hold these at most $l=2(a+u)$ labels and all labels meeting j. The candidate restriction is now known. Wherever it is deficient, choose a nonzero equation by index. On the event under consideration that equation is necessary for the character pullback on j alone.

If $B_j$ is outside the span of the held labels on both signs, $Y_j$ is uniform on the whole ring at this smaller observation. Thus the equation costs at most $2^{-3645}$ including the sparse union. This argument drops the event specifying the actual basis and rank before using the uniform law. Otherwise $B_j$ belongs on at least one sign to the span of these label rows. This space is fixed by the request and the index choices, before reading **any** label values. If r is the larger rank of labels meeting j, [one-sign projection](../deficient/one_sign.md) gives $11r-b_j(\varnothing)\le l+r$. Consequently the full row of j has cap
$$
              l+\left\lfloor\frac{l+b_j(\varnothing)}{10}\right\rfloor .
$$
The calculation in [minimum.cpp](minimum.cpp) uses this cap even on crossings with T.

## Deterministic elimination

1. Enumerate each mask, block and band and all nonnegative $o,p$ with $7a+o\le p$ and $11p\le nH+(0,10,17)_e$. When a cap exceeds the physical width use 256. [The transfer](graph.hpp) counts a crossing once. The function `touching` counts a crossing when either row is in T and otherwise counts only labels inside selected rows. At fixed crossing choices, `Limits.upper` uses the smaller of the maxima for the first-touch and whole-row bounds. Even if the maximizing cut choices differ, this is an upper bound.
2. Retain pairs $(T,D)$ passing at least one possible increment with no fixed rows specified. At this step ignoring c for zero increment relaxes both the slack and the endpoint test. Require a possible exchange for every duplicate. For each j in C, if no exchange with a possible cap-$p+1$ member of T exists in this list, place j in F. This set is allowed to underestimate the number fixed.
3. Try each row of the endpoint table with these fixed positions. Apply the cap $p+1$ separately to each member of T, counting failures. At most $|D|$ failures can be representatives. All other failures are coloops since every nontrivial circuit outside duplicate classes is inactive on one sign. Subtract $|D|$ and apply the maximum in the table.
4. If the resulting lower bound in the first case equals e, every such coloop uses exactly one endpoint. Each admits the [conditional cap](../deficient/thin.md#two-conditional-caps) $p+a+3$ when moved after all other interiors. Require at least e successful reorderings among the failures. The implementation discards all caps requiring T to have been read in full for this separate order. Duplicate representatives are never required to move.

[The replay](minimum.log) checks 810,646 profiles across the eight choices of $(n,e,a)$. It retains 50,417 pairs before exchanges and 38,814 after testing the partners, and none after the remaining tests. [The graph control](graph_check.cpp) reconstructs the intervals, whole-label packing and reverse transfer independently.

## Cost

Retain the earlier [activation and half-surjectivity exceptions](../shifts/argument.md#which-rows-are-active), including the boundary case. The character estimates use the same pointwise and local offset families as [the earlier proof](../deficient/three_short.md#costs). The added equations for j use at most one choice of sign, T, the additional endpoint, and j per mask, layout and orientation. Even allowing six blocks, four bands, 512 masks, four choices of signs, nine rows, 128 bases, three endpoint choices and 128 further subsets gives fewer than $2^{36}$ projected-half comparisons at $2^{-3645}$ each. The one-sign tests use priorities with four levels, a basis, one of the fixed spaces or a local label set and a possible partner. Allowing 128 basis choices and 512 space and partner choices in addition to all $4^9$ priorities, the layout, mask, sign and row choices gives fewer than $2^{54}$ tests at $2^{-137}$ each. No probability is multiplied by the number of trial rank assignments.
