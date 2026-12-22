# Two properties of the original L1 masks

We use two independent copies m and n of the unselected proposal masks in rows 66 through 108. Each row in each copy is independent. These are the [width 128 unfiltered draws](../../refs/schedule-catalog.tsv#L94) in [the bit stream](../../refs/stream.rs#L10). There are $2^{129}$ equally likely rows with colex rank below $2^{98}$ and 31 signs. In particular $\binom{126}{31}<2^{98}<\binom{127}{31}$, so the last possible nonzero position is 126. All counting below is on these draws. We use an upper count of ternary sequences only for the numerator.

Let $K$ be the point field of size $Q=q^4$. Use polynomials truncated modulo $x^{126}$. In each row r let
$$
 f_r=\sum_{j=0}^{126}m_{r,126-j}x^j,\qquad
 g_r=\sum_{j=0}^{126}n_{r,126-j}x^j.
$$
We count all 127 ternary entries, including the one discarded by truncation. For two polynomials $L,N$ of length 126 over K take the 4,816 entries
$$
 D_{r,t}(L,N)=[x^{t+14}](1-8x^{16})(f_r L+g_r N),
 \qquad 66\le r\le108,\quad 0\le t<112.                     \tag{1}
$$

## Distance for all early pairs

Except on probability below $2^{-367}$, **every** pair with a nonzero coefficient at some index below 10 gives at least 740 nonzero entries of (1). The pair can depend on all masks.

Choose the first active index $j<10$ and a polynomial active there. Rescale both so this coefficient is one. There are at most twenty choices. Take L as the chosen polynomial by symmetry. The remaining possible pairs form an affine space of dimension at most 251. Freeze all g. For each row expose the f coefficients outside $[14-j,125-j]$, at most $3^{15}$ choices. Scan the rows and within each scan $t=0,\ldots,111$. At each step (1) is the sum of one fresh ternary value and an affine expression on the parameter space using earlier or frozen entries. The fresh index is $t+14-j$. The factor $1-8x^{16}$ leaves its coefficient one.

Mark an entry as an error if we skip imposing the equation $D_{r,t}=0$. Maintain the nonempty affine solution space of the equations imposed. Give each error weight $z=9/100$ and put $T=3/(1-z)$. At a node of dimension d with h entries still to scan, an upper bound for the total weight of the necessary branches is
$$
 T^d(1+2z)^h.                                               \tag{2}
$$
At the end this is at least one. For a constant affine expression, impose the equation whenever possible and count the other ternary values as errors. At most one value works, so the weighted factor is at most $1+2z$. For a nonconstant expression, for each value either skip with weight z or impose equality and drop the dimension by one. The factor is then $3z+3/T=1+2z$. This proves (2) by induction. Given these branch bounds, [AdaptiveCount.branches and seed](../pool/modules/AdaptiveCount.lean) prove the recurrence estimate and its stated instance. We never have to specify the unknown K-valued coefficients. For each actual solution with few nonzero entries, follow a branch imposing all its zero equations. Its weight is at least $z^{740}$ if the distance fails.

The resulting union bound, uniform for all frozen g, is
$$
 20\cdot 3^{645} T^{251} (1+2z)^{4816} z^{-740}2^{-129\cdot43}<2^{-367}.
$$
This counts sequences before any support test in the numerator, then uses the actual number of allowed masks in the denominator.

## Eleven disjoint row pairs

Except on probability below $2^{-380}$ there are eleven disjoint pairs of rows, each giving rank at least **199** over K for the 224 entries in (1) from those rows.

For a pair use the two-by-two matrix with rows $(f,g)$ and $(r,s)$ in the truncated polynomial ring. Give zero valuation 126. Permute rows and columns so f has minimum valuation a. If $a<126$ write $g=fv$ by inverting the unit part of f. Put $b=\operatorname{ord}(s-rv)$, so $b\ge a$ and the choice of quotient does not matter. Set $b=126$ if $a=126$. The projection to degrees 14 through 125 in the two rows has rank at least
$$
 252-\max(a,14)-\max(b,14).                                 \tag{3}
$$
Indeed take $L=X-vY$, $N=Y$. Varying X in the first output gives rank $126-\max(a,14)$. At $X=0$ varying Y gives $126-\max(b,14)$ in the second output alone. Multiplication by $1-8x^{16}$ preserves the ideal of each order. No change of basis mixing discarded output coordinates with retained ones is used.

[AdaptiveCount.pair](../pool/modules/AdaptiveCount.lean) checks the sufficient rank when $a\le26$ and $b+(a-14)_+<40$. Call a pair good if the sum of the two maxima is at most 53. Greedily removing good pairs either gives eleven or leaves a subset of at least 23 rows without a good pair. Test any fixed subset of 23. For $0\le t\le40$ a specified initial string of length t of a reversed row has probability at most
$$
 p_t=\min\left(1,\binom{127-t}{31}/2^{98}\right).
$$
Indeed h prescribed signs leave at most $2^{31-h}\binom{127-t}{31-h}$ choices. [The integer check](rows.py) compares every such count with the one at $h=0$.

If the minimum valuation in the subset is at least 27, use $p_{27}^{46}$. Otherwise choose an anchor row attaining the minimum a and choose the anchor column deterministically from that row. Condition on its two masks. Each of the other 22 rows must have r divisible by $x^a$, and $s-rv$ divisible by $x^b$ for $b=40-(a-14)_+$. Indeed any smaller order would give a good pair. Here $b\ge a$. Require the first a zeros of r, then fix r. This prescribes the first b entries of s. The two masks in that row are independent, so the cost is at most $p_a p_b$. Thus the total failure probability is bounded by
$$
 \binom{43}{23}\left(p_{27}^{46}+23\sum_{a=0}^{26}
                 (p_a p_{40-(a-14)_+})^{22}\right)<2^{-380}.
$$
The [exact calculation](rows.log) verifies both probability estimates and the later sum using these ranks.
