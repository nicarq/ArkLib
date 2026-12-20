# Three surviving directions on one sign and one on the other

Take the original honest proposal law and fixed request of [rankone.md](rankone.md). The post-target signature $(3,1)$ is excluded outside the earlier comparisons and the tests below. The [high bands](circuits.md) have already been treated. Take a low band and use the original target K. Call the post-target rank-three sign the first sign. All earlier ranks and dependencies refer to z, **before** holding the entries of K.

## The earlier projection

By [starting.md](../interiors/starting.md#three-pairs-of-interiors), the post-target arrangement on the first sign consists of three interior pairs A, B, C and a triple with an interior i and the two endpoints. Every three of the four projective directions are independent. All six members of the pairs move on the second sign after exposure. Indeed that proof covers a pair with only one active member on the second sign. It also covers a mixture of active and inactive pairs there. With all pairs inactive a line on that sign moves at most i and the endpoints, already [covered](../interiors/quotients.md). In particular all nine rows are live.

Call a pair common if its members were already parallel on both signs at z. A common pair $j,k$ is local if $B_j-cX^tB_k\in L_{jk}$ on both signs for one whole-ring scalar monomial. The [strip test](../projections/strips.md) gives cap 15 on both rows of a local pair on either T0 rank sign. Write D for the **rows** of the local pairs.

Choose a set T as follows.

* Include i and one member of each pair. Include the other member of every pair that is not common.
* Sort the common nonlocal pairs by their **second-sign direction at z**. In each direction include the other member of just one pair.

Then both spaces $W_s=P_s\cap Z_K$ project fully on the addresses of T. To see this, consider a missing equation and use the [one-pivot test](../deficient/interior_projection.md#one-missing-pivot). Any freedom given a group on the first sign after K persists given that group at z.

A member of a pair with no partner in T cannot occur. It varies on both signs at z. Take its sibling as one group, then split the three other first-sign classes into two groups containing at most two classes each. Each of the latter groups leaves the target free on the first sign. For a pair not common, use the partner as a fourth group. It leaves the target free on at least one sign. This eliminates both members of every such pair. The same argument without a partner eliminates i if active on the second sign at z.

The only remaining pairs are common nonlocal, at most one per second-sign direction. For any one of these pairs give each of the at most two others its own group. If i remains, include it in either group. Each group leaves the tested pair's input free on both signs. Indeed on the first sign a group uses at most two other classes, and on the second sign i is now inactive. The whole-product [two-group pair test](../deficient/three_short.md#pair-tests-used-below) therefore excludes any occurrence of that pair. Its nonmonomial alternative uses the two merged groups. Its monomial alternative uses [the earlier offset law](../deficient/two_groups.md) and would require the pair to be local. This argument also works if only one member occurs, by using it as the output. Finally i by itself has the [sibling comparison](../deficient/two_short.md#the-boundary-case-of-the-sibling-argument) on the first sign. This proves the projection assertion.

Let H be the union of the common nonlocal pairs in a repeated second-sign direction, empty if none repeats. At most one direction can repeat. Write $d=|D|$, $h=|H|$, $m=|T|$ and g for the earlier interior rank on the second sign. The following are all possibilities, with G an upper bound on g. The final column applies in the first endpoint case below.

| d | h | m | G | Reduced G |
|---:|---:|---:|---:|---:|
| 0 | 0 | 7 | 7 | 6 |
| 0 | 4 | 6 | 4 | 3 |
| 0 | 6 | 5 | 2 | 2 |
| 2 | 0 | 6 | 6 | 6 |
| 2 | 4 | 5 | 3 | 3 |
| 4 | 0 | 5 | 5 | 5 |
| 6 | 0 | 4 | 4 | 4 |

In fact $g\le 7-d/2-\max(0,h-1)$ by just the specified parallelisms. No maximum-cardinality property of T is required.

## Endpoints

Let $v$ be the endpoint increment on the second sign, either zero or one. As usual $p=\max_s\dim L_s$. We use $\dim W_s\ge8m+4c$ on both signs, a cap J on endpoint fragments first read after all interiors and the exterior bound
$$
  1\le\dim(P_2|_{K^c})\le q=p+G+v-8m-4c .
$$
The exterior of $L_2$ has dimension at most $q-1$. The table uses the original G except for the first line.

| c | v | J | Conditions |
|---:|---:|---:|---|
| 0 | 0 | $p+1$ | Neither endpoint extends T, use reduced G |
| 1 | 0 | $p+G$ | At least one endpoint extends T |
| 2 | 1 | $p+G+1$ | Both endpoint halves in the kernel |
| 1 | 1 | $p+G+5$ | Local endpoint relation on the second sign |

Here extension means that the enlarged projection on both signs is full. For the last two lines use [the endpoint increment test](../deficient/three_short.md#first-remove-any-endpoint-increment) with interiors held. The kernel in question is that of projection onto the interior coordinates. In the local alternative, the larger rank of the T0 labels of the two endpoints together is at most five by [the endpoint path](smaller.md#pair-bounds). The endpoint caps follow from the endpoint inclusion as in [groups.md](../projections/groups.md).

For the first line, each endpoint must lie in the span of i modulo L on **each** sign. If an endpoint were free given i on one sign, use that singleton on that sign. Split the other three classes into two groups of at most two classes each. Each of the latter groups leaves the endpoint free on the first sign. The one-pivot test for the endpoint extends T. Thus both endpoints have the asserted known cap after the interiors. With $g=7$ in the first pattern or $g=4$ in the second, there is a paired member j outside H that varies alone on the second sign at z, fixing all interiors other than itself and both endpoints. In the second pattern, H, the two outside members and i are independent as four directions. This isolated member varies on both signs and still moves on the second after K. The [two-lift inclusion](../deficient/two_lifts.md#when-a-row-has-many-interchangeable-companions) with empty companions gives a comparison or puts that row in $L_2+Z_{K_j}$ on the second sign, contradicting that movement. This proves the two reductions.

## One further price for a short edge

Use [the weighted path](../twolive/projective.md) with its cost transfer also for $d'=4$, where $d'$ is the smaller circular separation of the two eleven-slot grids. For this extension the consecutive edges must have full widths four and seven, both in the tested column set, and the first must begin at a true cut after the initial edge.

Only a gain at the first edge followed by no gain at the next needs proof. Suppose the second edge loses no homogeneous dimension. Hold the native groups 0, 1 and 2 of the incoming label, enough for slots 0 through 3. A deterministic solution with nonzero coefficients is then known for the earlier system. The new slot 4 has seven fresh planes in native group 3. Its value and the aligned slot 0 in the other row now determine each other. Let t be the scalar rank of the other row's first native group at this observation. If $t\ge240$, allowing all assignments to the seven planes gives cost at most
$$
                   8^{7\cdot256}(8^3/q_0)^{240}<2^{-143}
$$
for $q_0=2^{32}-99$. Otherwise hold the other row's first group. At least 17 independent coordinates remain in group 3 of the incoming label, which was independent of its first three groups. Specifying seven planes costs at most $(8^4/q_0)^{17}<2^{-339}$. This uses the affine scalar marginal with the opposite T0 component held, before conditioning on either test. It proves the extra dimension loss, allowing prices five and six instead of four and seven.

## The rank count

For every choice of two of the six paired interiors, start the label basis at that pair R. This need not be one of A, B, C. The physical layouts are those of [rankone.md](rankone.md#counting-independent-t0-labels). On the second sign the two rows are parallel off K modulo the exterior of L. Bound their joint T0 rank on either sign by the weighted path with budget q. If both are in H, also use that path on all columns with budget $p+1$, since they are already parallel before K.

Take a T0 extension basis on the sign of rank p, starting with all labels meeting R, then the remaining interiors and finally the endpoints. Every remaining label avoids R entirely. Each row has exterior cap q on these labels since the exterior space of P on the second sign is known from L and either member of R. Charge every fragment to this cap. Also use the following constraints on labels avoiding R.

* Each row of D has cap 15.
* When R meets H, all other members of H have cap $p+1$ by their earlier parallelism to a held member.
* Each endpoint has cap J on fragments of labels avoiding all interiors.

For the local endpoint alternative, run a second order reading the endpoints just after R. Add at most five ranks for them and count only the remaining labels avoiding both R and the endpoints. In each order the first-label rank allowance plus the maximum remaining count must reach p.

[threepair.cpp](threepair.cpp) enumerates the six block starts and four low bands, all choices of i and of the disjoint masks D and H, the seven patterns and four endpoint cases, and every $p\le211$ with $q\ge1$. For the residual count a two-state transfer records the selection of each boundary crossing. The selected crossing pays both fragment costs and contributes one label. An outer cut is one local choice. A held row requires no remaining labels on the row or at either cut. Among uncut labels in a row, those of smallest exterior cost maximize the permitted count. The enumeration need not test independence or select any specific hidden mask of nonzero labels.

Run `bash check_threepair.sh`. There are 7,112,112 profiles and none passes every required pair. [verify_threepair.py](verify_threepair.py) checks the scalar prices exactly, reconstructs the table by enumerating assignments of directions, rebuilds the labels by slot and runs the transfer backwards. It first omits the price change at separation four. Only block 28, band zero, $i=4$, $p=58$, $d=h=c=v=0$ remains. The extra price excludes that profile.

For the path equations allow six blocks, four bands, four sign pairs, 72 ordered row pairs, two column sets, 100 steps and four tests per step. This is below $2^{26}$. The rank tests allow the same layouts and signs, 72 starting pairs, two orders, nine rows and 128 space or partner choices, fewer than $2^{25}$ tests. No live mask choice is needed here. Each costs below $2^{-137}$ on the original proposal law. After the $251/250$ multiplier this additional cost is below $2^{-109}$. The comparison prices for projected halves, two groups, endpoint increments, isolated movers, strips and post-target classes remain those in the cited proofs. No probability is charged by enumerating hypothetical rank profiles.
