# Eight scalar differences

Let $Q=2^{32}$, $q=Q-99$ and $D$ be the eight ordinary digits of $99+x$ for a field word $0\le x<q$. This calculation bounds the probability $B_8$ that all digit differences vanish on a uniform eight-dimensional additive cube over $\mathbb F_q$. The [exact upper bound](cost.log) is **$B_8\le0.003147954053$**, sufficient for $0.72\cdot2^{-99}$ in the [two-target comparison](../interiors/ranks.md).

## Count the coarse wraps first

Write the nine uniform inputs as $x_i=Bv_i+t_i$, where $B=16^5$ and $A=Q/B=4096$. For an upper bound enlarge the inputs to $[0,Q)$, keeping the original denominator by multiplying the final bound by $(Q/q)^9$. The $v_i$ and $t_i$ are now independent uniform inputs modulo $A$ and $B$. Retain the original constraints until the bounds on wraps have been derived.

At a vertex $S$ of size $j$ write $\sum_S$ for the sum on $S$ and input zero. The field wrap $w_S=\lfloor\sum_S x_i/q\rfloor$ is between zero and $j$ on true inputs. Thus
$$
 \sum_S x_i-qw_S=B R_S+\sum_S t_i+99w_S,\qquad
 R_S=\sum_S v_i-Aw_S.
$$
The extra 99 in the digit address is applied after this reduction. Discard the event that $\sum_S t_i+99w_S\ge(j+1)B$ anywhere. It cannot happen at $j=0$. Else every participating $t_i$ must be at least $B-99j$. The padded probability is at most
$$
 \epsilon=\sum_{j=1}^8\binom8j(99j/B)^{j+1}.
$$
Outside this event $-j\le R_S<A$. Put $z_S=\sum_S v_i\bmod A$ with values in $[0,A)$. Besides $z_S$, the only possible lift is $z_S-A$, available if $z_S\ge A-j$. Call such a vertex marked. All digit sums vanishing implies the alternating sum of the reduced representatives vanishes as integers, so $\sum_S(-1)^{|S|}w_S=0$, where this outer sum ranges over vertices. The alternating sum of $R_S$ must therefore vanish too.

For a given set of vertices choosing the second lift, all wraps are determined by the coarse inputs. Forget the constraints making them valid. The five low digits come from sums of the $t_i$ with fixed vertex offsets $99(1+w_S)$. By [cube reflection](../faces/count.md#two-histograms) on two pairs of digits, then one digit, their success probability is at most
$$
 y=P^2D_1.
$$
Here $P$ is the ordinary probability of both digit equalities on the group of order 256, and $D_1$ that of one digit on the group of order 16. At each step the lower digits already revealed give fixed carries at the vertices. The remaining high digits of the nine low inputs are still uniform. These bounds hold for each fixed choice of coarse inputs and lifts.

## The last low digit limits the cost of a lift

For a vertex of size j with $z_S=A-\ell$, $1\le\ell\le j$, choosing the second lift requires
$$
                     \sum_S t_i+99w_S\ge\ell B.
$$
Write $t_i=u_i+(B/16)a_i$ with $0\le u_i<B/16$. Even after fixing all $u_i$, the $j+1$ top digits $a_i$ of these low inputs stay independent uniform in $[0,16)$ on the padded grid. Since $99j<B/16$, a necessary condition is
$$
                        \sum_S a_i\ge16\ell-(j+1).
$$
If this fails, even the largest lower parts and correction give a sum strictly less than $\ell B$.

Let $t(j,\ell)$ denote the probability of this digit inequality. For fixed coarse inputs and a specified set of second lifts the first four low digits still cost at most $P^2$. For the fifth digit we can take the smaller of $D_1$ and the probability for any one of the specified lifts. This is the intersection of necessary conditions on the same digit inputs. There is no independence assumption between the alternating sum and the lift inequalities.

Put $b(j,\ell)=\min(1,t(j,\ell)/D_1)$. Define the weights
$$
 \begin{aligned}
 \mu_1&=\frac1A\sum_{j=1}^8\binom8j\sum_{\ell=1}^j b(j,\ell),\\
 \mu_2&=\frac1{2A^2}\sum_{j,k=1}^8\binom8j\left(\binom8k-1_{j=k}\right)
   \sum_{\ell=1}^j\sum_{r=1}^k\min(b(j,\ell),b(k,r)).
 \end{aligned}
$$
The [arithmetic check](cost.py) computes the tails by multiplying the digit polynomials and independently by inclusion and exclusion. It checks both the size counts and the direct sum over distinct pairs of vertices. We have $\mu_1<0.167320$ and $\mu_2<0.014235$.

## Only a few marks matter

Let $H$ be the ordinary probability of a zero alternating sum of the representatives on the group of order 256. The analogous probability for the $z_S$ is at most $H$. Indeed condition on the low digit of each $v_i$. The upper two digits now form a cube modulo 256 with fixed offsets and a prescribed integer alternating sum. Reflection and character inversion bound its probability by the diagonal zero probability $H$. This uses the integer represented by the two digits, without requiring the two digit sums to vanish separately.

Let $M$ be the number of marked vertices and $\mu=\mathbb E M=\sum_j\binom8j j/A=1/4$. Any two or three distinct vertices of the coarse cube have independent uniform values. Their input coefficient rows start with one and are distinct binary rows. Any dependence among at most three such rows modulo two would require two equal rows. A full minor has odd determinant, hence is invertible modulo $A$. In particular $\mathbb E\binom Mi\le\mu^i/i!$ for $i\le3$.

* With zero second lifts the required coarse probability is at most $H$.
* With exactly one second lift, fix its vertex and condition on its coarse value. Put it at the origin by reversing cube directions as necessary. The steps remain independent uniform. Use seven common steps to write the alternating sum as the difference of two face sums. The first face has fixed origin. The other origin is independent uniform. Given the common steps the desired value thus costs at most the largest atom of the face-sum distribution for a uniform origin. This atom is at most the square root of the sum of squared atoms. Averaging by Jensen gives at most $\sqrt H$ because the average collision probability is precisely the coarse zero probability. The fine part costs at most $y b(j,\ell)$ at this vertex. Summing at each exact coarse value therefore costs at most $y\mu_1\sqrt H$.
* With exactly two second lifts, the exact pair of marked values has probability $A^{-2}$. After the fine part, sum over the two distinct vertices to get at most $y\mu_2$.

For three or more second lifts, given all coarse inputs pay the smaller of one and $y\sum_{k=3}^M\binom Mk$. This is at most $\binom M3/35$. For $M\ge7$ the right side is at least one, and the [exact check](cost.py) covers $M=3,4,5,6$. The complete bound is
$$
 B_8\le (Q/q)^9\left[\epsilon+y\left(H+\mu_1\sqrt H+\mu_2\right)
                   +\frac{\mu^3}{210}\right].
$$
All three uses of the marker probabilities are unconditional on the fine part. A vertex may be marked even when only its first lift is feasible.

## Verifying the counts

Use the [opposite-face method](../faces/count.md) on the ordinary cyclic grids only. On 256 points the two histograms record the alternating sum of residues and, for the joint histogram, also that of the low digits. Divide the alternating sums by 256 and 16 respectively, which is exact for faces of dimension at least two. Each histogram gives a collision count by summing the squared bin sizes. The ordinary zero test on the two digits is equivalent to agreement on both recorded quantities. The step tuple is sorted with each representative in $[0,128]$. Its weight counts permutations and sign choices, with no extra factor for 0 or 128.

[The first counter](eighth.cpp) uses the seven-step symmetry. Reflecting a basepoint $x$ to $255-\sum s_i-x$ modulo 256 interchanges complementary vertices and complements each residue and its low digit. Since seven is odd the two negations cancel in the alternating sums. This reflection has either no fixed points or two. A consecutive half starting just after the reflection axis gives one representative per two-point orbit. In the two-fixed-point case include both ends with weight one. The same symmetry works for orders four and six.

[The second counter](independent.cpp) uses repeated integer differences on arrays and all 256 basepoints. Neither counter uses floating point to count. Each of the two divided sums has absolute value at most 64. The joint histogram uses radix 129. Partial counts in each bin are at most 256. A tuple has weight at most $2^7\,7!$ and there are $256^7$ steps with multiplicity, so the total collisions fit in 128 bits. The first counter accumulates at most 129 last-step contributions at a time before adding to its wide accumulators. The one-digit calculation uses all sorted steps modulo 16 with the same permutation and sign weights.

At order eight the [count](eighth.log) represents $256^7=72,057,594,037,927,936$ step tuples by 138,432,467,745 sorted tuples. At orders four and six the joint counts also agree with the earlier [face calculation](../faces/faces.log). Run `bash check.sh` here to build both C++17 counters and reproduce the complete result. The two large counts can take hours. Use `bash check.sh --from-counts` to check just the arithmetic from the stored integer counts.
