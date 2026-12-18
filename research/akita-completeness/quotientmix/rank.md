# Leaving one compression quotient free

## Experiment and target

Use the [fixed root, ordinary query, rank and tail hypotheses](../partialrank/rows.md#inputs-and-events). In particular $q=2^{32}-99$, $F=\mathbb F_q$, $R_d=F[X]/(X^d+1)$, $U$ is one uniform vector of 2,560 entries in $R_{2048}$ and $T_0=MU$. The sum of the two root rank deficits is at most 42. Work at fixed independent prospective coins, including a passing L0 coefficient proposal. The calculation neither observes which later attempts pass nor conditions on reaching L3. Intervals exclude the upper endpoint.

Let $S_1$ be the L1 source with 110 rows of 256 big entries, $T_1=S_1U_{[0,256)}$. Follow [the corrected assembly](../reference/model.py), [opening evaluations](../moving/points.hpp#L87), [product order](../moving/history.hpp#L161) and [band cuts](../law/prefix.hpp#L8). Products A denote the ordinary response relations, B the ordinary image compression products, D the ordinary opening products. A width-256 ordinary product has coefficients 0 through 510, with a zero appended. At L1 the B bands use rows $[0,27),[27,55),[55,82),[82,110)$ respectively.

Write $B$ for the last of these four B1 products. Each target $a=0,1,2,3$ of block 29 uses [the following layout](../unseen/argument.md#the-available-data). We will keep the reduction $B\bmod(X^{256}+1)$ fixed and let its 255 high coefficients $B_{256},\ldots,B_{510}$ vary. One slot at offset 25 in the existing source encodes those coefficients and the final zero. The corresponding setup entry is $U_{64a+25}$.

We first bound the directions in which the *ordinary* $B$ can be constrained. For a coefficient functional $c\in F^{511}$ let $H(c)_{ij}=c_{i+j}$ for $0\le i,j<256$. This is the pullback through ordinary convolution with a width-256 multiplier. We show that, except on the mass below, every constraint on $B$ has Hankel rank at most 61. This is weaker than demanding that $B$ be uniform on all 511 coordinates.

## One deletion works in both factors

On columns $[16,256)$ compare rows 82 through 108 against the span of all rows 0 through 81 of $S_1$. With high probability one may delete **the same single row** from the 27 in both field factors, leaving 26 independent rows modulo the earlier span in each factor.

Suppose no deletion works. Consider the nonempty supports of relations modulo the earlier span in either sign. There must be two incomparable supports. Otherwise any index in a smallest support belongs to them all and deleting it works. More explicitly, choose a smallest support, one index in it, and a support missing that index. The second support has an index outside the first by minimality. See [commonDeletion](QuotientMix.lean). Thus two distinct rows each lie in the span of the earlier rows and the other 25, possibly using different signs. Each expression can omit the other dependent row. There are at most $2\binom{27}2+27\cdot26$ choices, distinguishing equal and different signs.

Use the [density and digit calculation](../partialrank/rows.md#local-density-and-digit-count) once, before observing T0. The 60 response rows and five opening rows are fixed. Row 65 includes openings and T0 digits. On these columns its image indices are disjoint from those of rows 66 through 108. All these latter rows also have disjoint image indices. Hence on the independent grid, after fixing the rows other than the two selected, their digits are independent. The containing spans have dimensions at most $82+25=107$. A projected row is recovered from at most 107 pivot slots. Its short projection is injective, each pivot has at most $8^{2048}$ values and any prescribed row costs at least $256\cdot5585$ bits. This gives failure mass at most
$$
 2\left(2\binom{27}2+27\cdot26\right)
 2^{32768\cdot42-512(5585-24\cdot107)}
 < 2^{-168436}.
$$
This argument uses a single density factor for both rows even when the two relations use different signs. The omitted row can be chosen deterministically from T0. We retain the [unused-column test](../partialrank/rows.md#rank-tests) giving rank at least 12 per sign on $[224,256)$.

## What can be known before testing the rank

Expose T0 and the eight ordinary B0 products. Use the [auxiliary right inverse](../partialrank/products.md#select-auxiliary-residues) on big addresses 649 through 1,407 and the fixed tail repair on $[1408,2560)$. This is the common auxiliary test already used for the [first 296 comparisons](../partialrank/products.md#the-first-296-comparisons). With T0 fixed its success is determined. On success **every** change to the first 256 tape entries can be extended linearly to preserve T0 and B0, without changing any other entries below 640. The projection onto those first 256 entries is therefore still uniform at this point.

Expose $T_1[0,82)$ only. The multipliers for rows 0 through 108 are known given T0 and the coins. By the common deletion, the other 26 retained T1 images are jointly uniform in $R_{2048}^{26}$ given these data. Independence follows from surjectivity modulo the 82 rows, which holds already on columns 16 through 255. In particular this step has paid **no** density loss for the values of A0, D0 or either binary stage. We have not observed them.

For the rank test restrict the original 256 entries of a variation to a fixed address set. Start with $[16,216)$ and delete the following entries.

* Delete $64a+[0,53)$ to hold the setup at every used block 29 slot fixed.
* Delete eight addresses $8i+[0,8)$ for the omitted image $82+i$.
* Delete $C=[129,141)\cup[151,153)\cup[184,195)$.

Denote what remains by $D_a$. For $a<3$ also allow variation on $V=[224,256)$, disjoint from the exclusions. For $a=3$ use $V=\varnothing$. Extend by the same two repairs. All later restrictions apply to this space of variations.

The last exclusion lets us determine the necessary maps without revealing the rest of L0. In row 109 the T0 digits end just before column 128. Beyond that the first 256 words of consistency are known, each with eleven digits. A0 high digits occupy the next $2048\cdot11$ positions. Its touched columns are exactly $[129,141)$. The eight B0 quotients are known. The D0 quotient touches columns 151 and 152. The B0 bits are known. From the first D0 bit through the last chain entry, columns 184 through 194 suffice. Partial columns are discarded whole. See the [ordinary placement](../reference/profiles.cpp#L63) and [binary chain](../moving/history.hpp#L74). Now the restriction of every $S_1$ row to the allowed addresses is known.

## Observations on the restricted space

After all T1 values have been measured we will also fix A1, D1 and the first three ordinary B1 products. Before seeing the 26 uniform images, we already know the following *restricted pullbacks* of the observations.

| Observations | Scalar dimension charged | Reason the maps are known |
|---|---:|---|
| A0 and D0 | $2047+511$ | Their variations use the fixed response and opening, including the changes at both repairs. |
| First product on B0 bits | $255$ | Its multiplier is determined by B0. All remaining L0 binary maps read addresses below 16. |
| All 110 T1 products | Treated separately | The varied columns of $S_1$ avoid $C$. The repairs miss every T1 address. |
| A1 | $2047$ | Modulo the T1 observations only the product of the response with the varied tape matters. Its multiplier in a varied column depends only on that column of $S_1$ and on the masks. |
| D1 | $511$ | The only possibly unknown opening row is 109. Its two big addresses are 218 and 219, outside the variation. |
| First three B1 bands | $3\cdot511$ | Their multipliers read only $T_1[0,82)$. |

A0 and A1 are zero after reduction. Their high coefficients suffice. At A1 the term involving T1 is already in the T1 span. The scalar part $P$ has dimension at most 6,904. Fixing $U_{[0,16)}$ and the used target tape entries adds no cost on this variation. The [L1 binary chains](../moving/history.hpp#L74) are determined once all reductions and these first 16 entries are known. They impose no further observations before fixing the reduction of $B$.

Write $W$ for the T1 pullback space on $D_a\cup V$. It is invariant under simultaneous big rotation, since T1 is linear over the big ring and the repairs miss it. On $V$ the pullback of $B$ vanishes. Let $Z$ be the subspace vanishing there. Then $W_0=W\cap Z$ has dimension at most $w$ over each big field, with $w=98$ for $a<3$ and $w=110$ otherwise. This uses the 12 unused directions per sign. The quotient $((W+P)\cap Z)/W_0$ injects into $(W+P)/W$ and has dimension at most 6,904 over $F$.

## How much of a Hankel pullback can fit

For fixed $c$ with rank $r$, write $L=\operatorname{im} H(c)\subset F^{256}$. On each $j\in D_a$ the pullback consists of eight vectors in $L$, one for each native width-256 slice. Let $A=(L^8)^{D_a}$ with zeros on $V$. In each big sign the projection of $L^8$ lies in $L^4$. Indeed projecting a big slot combines slice $k$ and slice $k+4$ by scalar coefficients involving a square root of minus one. The same statement holds in dual coordinates because recovering the two coefficient functionals also takes scalar combinations of those slices.

In each sign choose at most $w$ coordinate positions determining a vector of $W_0$ in that sign. Its projection from $W_0\cap A$ at each of these positions has at most $4r$ scalar dimensions. The pivot positions can differ between signs. Together the two projections determine the vector, so
$$
 \dim_F(W_0\cap A)\le 8wr,\qquad
 \dim_F((W+P)\cap A)\le 8wr+6904.
$$
This uses the **repetition of the same Hankel image** in all eight slices. An arbitrary subspace of dimension $8r$ in a big slot would not justify the first estimate.

Now take a relation on the ordinary $B$ on the kernel of the fixed measurements. Its pullback restricted to this variation has to lie in $W+P$. On $j\in D_a$ the eight multiplier slices are the eight radix-16 planes of raw group $j\bmod 8$ of row $82+\lfloor j/8\rfloor$. These are disjoint groups of the 26 uniform images. Enlarge each field word to the full $16^8$ balanced strings. This costs less than two in total since $99\cdot26\cdot2048<2^{31}$. The grid map to $A$ has scalar rank $8r|D_a|$. Requiring its value to be in $W+P$ forces at least $8r(|D_a|-w)-6904$ independent scalar equations. At each pivot at most one of the sixteen digits works once the nonpivots are fixed. We use the rank of the inverse image in the *digit variables*, without assuming uniformity on $A$.

| $a$ | Addresses before the common deletion | Minimum retained | $w$ | Minimum gap |
|---:|---:|---:|---:|---:|
| 0 | 138 | 130 | 98 | 32 |
| 1 | 122 | 114 | 98 | 16 |
| 2 | 136 | 128 | 98 | 30 |
| 3 | 154 | 146 | 110 | 36 |

By [Dwivedi and Grinberg](https://arxiv.org/abs/2109.05415), at most $q^{2r}$ sequences have rank $r$ for $r\le255$. For $r=256$ use $q^{511}\le q^{512}$. The probability of any constraint of rank at least 62 is bounded for each output by
$$
  2\sum_{r=62}^{256}q^{2r}16^{6904-8r(|D_a|-w)}.
$$
The minimum bit margin before the leading two is $4(8\cdot16\cdot62-6904)-64\cdot62=160$. The four bounds together are below $2^{-157}$. At rank 61 this argument fails. With a gap of 15 the rank-62 argument also fails. The [enumeration](bounds.log) checks all possible common deletions.

The bad rank event has been bounded on the earlier distribution. The rank itself is determined by the observations through T1 and fixed coins. We can now expose the remaining observations in order and use the [quotient comparison](mixing.md) on good fibers. We never require the 26 raw images to stay uniform after the rest of L0 has been revealed.
