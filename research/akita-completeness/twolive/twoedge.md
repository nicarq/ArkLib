# When one sign has two moving interiors

Take the law and notation of [the minimum projection argument](minimum.md). In a low band suppose $m=a\ge2$ and both ranks after K are one. Call the sign of larger earlier interior rank the chosen sign, preferring positive endpoint gain in a tie. The other sign is the opposite sign. Use the sets $C,D,N,E$ of [the first transfer](positive.md). Write $X=C\cup D$ and $x=|X|$.

In each case below the **tested sign** has just two moving interiors after K. It must move both endpoints as well by [the line estimates](../interiors/quotients.md#nonmonomial-triples-on-one-sign). Both endpoints are retained. Use $p=\dim L$ on the tested sign alone for the numerical count. We do not assume that p is the greater of the two ranks.

## Two or three common interiors

This case finishes the 24 profiles with two common interiors in [the positive-gain count](positive.md), the rows with $|C|\le3$ in [the shallow count](shallow.md) when the opposite sign has two movers, and the possibility of three marked coloops at $a=3$ with just two opposite movers. Test the opposite sign. In all cases $D$ is empty. Hold the products on N given z as in [the three-interior observation](cohort.md#smaller-observation). Use the $8x+8$ addresses V of X and both endpoints. The following arguments also apply at $x=4$ with two marked coloops and no duplicates.

The opposite sign is unchanged by holding N. On the chosen sign the X products remain independent. The sibling comparison forces projection onto all $8x$ interior positions from each $P_s\cap Z_V$. Write g and v for the earlier interior rank and endpoint gain on the opposite sign. We have $g+v\le x$. Indeed, otherwise all x interiors in X would be independent on this sign and $v=1$. The relation between the endpoints would involve at most one of them by [the disjoint-lift argument](positive.md#interior-types). Every other interior in X would be stationary after K.

Both intersections have dimension at least $8x+4$. This follows from the endpoint-only projection when either sign has positive gain. Otherwise at least two members of X occur in the chosen endpoint expansions. An expansion on two or more members already gives the extension by four positions. In the remaining case there are two distinct singleton partners. If neither endpoint extends X, [the single-endpoint argument](minimum.md#a-local-consequence-for-any-genuine-basis) gives two local monomial pairs. It applies with N held since both partners vary on both signs there. Dropping the later indicators in the offset bounds gives the original local relations. Each partner and both endpoints now have unconditional cap 15. Every other interior has cap at most $p_*+1$, where $p_*$ is the greater T0 rank. Indeed any other member of X occurs in neither expansion and is a coloop on the chosen sign. By the full earlier basis projection and positive post rank, $p_*\ge7a+1\ge15$. This contradicts $11p_*\le9(p_*+1)+17$.

Take $c=1$ in the count below. Both endpoints have cap $p+x$ after holding the interiors. For $v=0$ they are in the span of L and the interior rows. For $v=1$ use [the endpoint comparison](../deficient/three_short.md#first-remove-any-endpoint-increment). It gives either both endpoint halves fully projected with cap $p+g+1$, or the local pair on the tested sign with cap 15. The latter fits since $p\ge7x+5$ by the dimension inequality below.

## Switching the tested sign

The last row of [the shallow table](shallow.md) has $x=a=4$, no duplicates, zero endpoint gain on the chosen sign and $|E|=2$. Here test the **chosen** sign. N is fixed on both signs. On this sign each unmarked coloop i satisfies $B_i\in L+Z_{K_i}$ by [the lift test](../deficient/two_lifts.md). The same is required of any member removed from E. Since $K_i\subset V$, these rows are stationary even after exposing V alone. Consequently the two marked members must move after K and so must both endpoints.

The preceding projection argument with $x=4$ still gives $8x+4$ supported dimensions. The earlier total rank on the tested sign is exactly x. Its endpoint cap after the interiors is $p+x$. Here the rank r after V is **one**. Indeed just four products can move, and all four still move after K. In rank at least two there would be either a singleton or two independent classes of size two, one containing an endpoint. Use [the class tests](../interiors/starting.md), allowing the linear character from the held products. This excludes both alternatives. Use $c=1$ without any local-pair requirement at $r=1$.

## Three or more marked coloops

Now take $a\ge4$ with at least three marked coloops, as in [the marked case](marked.md). Test the opposite sign when it has two movers. Both are in C since [the moving-duplicate count](shallow.md#a-duplicate-cannot-move-after-k) excludes D. Use the endpoint alternatives and dimension bounds of [the marked case](marked.md#the-endpoint-alternatives). The alternative with two inactive endpoints is impossible here. Thus either $c=2$ or $c=1$ with a local monomial pair consisting of an endpoint and another endpoint or a member of C. When D is present retain the original K and do not hold N.

## Row counts

Use [the packing test](marked.md#counting) with the following changes. Let $r_0=x-|D|+b$, with b the number of nontrivial classes in D. Put $Q=p-7r_0-4c$. If D is empty the supported projection gives
$$
   1\le r,\qquad \dim(L|_{V^c})+r=\dim(P|_{V^c})\le p+x-8x-4c=Q.
$$
When D is present, $\dim(P|_{K^c})\le Q$ by [the original budget](marked.md#budgets-on-the-tested-sign). As before allow all nine physical rows for the count, using the full band only as a relaxation of the exterior of K.

1. Use the two interior movers and both endpoints as the four rows moving after K. Test every pair among these four. With D present they consist of two members of C and both endpoints. Use the same caps on all remaining labels.
2. In the absence of D, at $r=1$ every active row is parallel after V. We give even the inactive members of X this allowance. At $r\ge2$ use [the same class restrictions](marked.md#projective-classes-when-d-is-absent). Require exactly the four indicated movers on passing from V to K.
3. At either $r=2$ or $r=3$, if exactly two active rows disappear and share one class after V, prioritize them together after the first pair as a second test. The rank of their labels is bounded by [the weighted path](projective.md) with budget $Q-r+1$ off V. Adding this to the full rank bound on the first pair is valid even for overlapping labels. Count only labels avoiding both pairs in this test.
4. At $x=2,3$ require no local pair. At $x=4,r=1$ with D empty also require none. These branches leave no profile even before a local-pair restriction. At larger x or $x=4,r\ge2$ use the marked alternatives above.

## The last layout

The rows tagged $2$ after the record type in [the forward count](classes.log) and [the reverse count](classes_control.log) give 52,297,056 trials. The first tests leave 51,320. Imposing the local alternative when required leaves just one. It has block 28, low band zero, $X=\{1,3,4,6,7\}$, $D=\{4,6\}$, interior movers 3 and 7, $c=2$, $p=41$, $Q=5$.

On the tested sign both duplicate rows are stationary after K, so each exterior belongs to the fixed exterior of L of dimension at most four. Each entire eleven-slot label outside the band must be zero by [the one-image test](../residualrank/zero.md#one-earlier-image-forces-a-projection). This argument can use any one such label, irrespective of the rank of the others. In particular there is an internal zero in the path of this pair. The [strip bound](../projections/strips.md) confines every active fragment on either row to the first two or the last two columns. But row 4 starts at residue
$$
             ((8\cdot28-124+4)256-16768)\bmod11=0
$$
and ends with a fragment of length three. Every fragment has length at least three. There is no fixed prefix here and [the zero pattern agrees on both signs](../lateone/sequential.md). This contradicts row 4 being live.

Run `bash check.sh` from this directory. The extra endpoint choices and both orders of the two pairs are among the 36 choices per pair and the four sign pairs of [the marked count](marked.md#replay). The one-label test allows 211 choices per row, block, low band, mask and sign pair, below $2^{34}$ tests at $2^{-137}$ each. All comparisons are on the fixed honest law before the original $251/250$ selection transfer.
