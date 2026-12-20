# Counting the missing coordinates with simultaneous digit tests

Fix the request and z as in `reverse/README.md`. Do this before conditioning on the target tape. Let $W_s=P_s\cap Z_K$ on the two big signs. Let $Y_i$ denote the retained part of a product. It occupies $k_i=4$ big target entries for an endpoint and $k_i=8$ for an interior. For any set of rows S write $r_s(S)$ for the dimension of the projection of $W_s$ to their coordinates.

Choose $j\in S$. Split $S\setminus\{j\}$ into d groups. For each group require separately that $Y_j$ can vary over its full raw space while the products in the group stay fixed. Use the affine law given z alone. Independence from the group on both signs suffices for an interior. For an endpoint either sign suffices, and it may depend on the group. Empty groups are legal. Define the combined deficiency
$$
 R=\sum_s(k_j-r_s(S)+r_s(S\setminus\{j\})).
$$
If R is at least the threshold below, there is a comparison for the entire target. The bias bounds hold conditionally at this z for **each fixed nonzero output character**.

| Groups d | Required R | Absolute bias below |
|---:|---:|---:|
| 2 | 1 | $2^{-149}$ |
| 3 | 2 | $2^{-160}$ |
| 4 | 3 | $2^{-128}$ |
| 5 | 5 | $2^{-126}$ |
| 6 | 11 | $2^{-128}$ |

The proof applies at any remaining rank. In particular these conditions use the directions before exposing target entries, even when exposing them removes all variation. No independence of the setup after a product observation is assumed.

A useful form of the contrapositive is to order the rows. For a miss the next row with a d-group split against its predecessors must add at least $2k_j+1-\mathrm{threshold}(d)$ to the combined rank of the target projection. Use zero as a further lower bound. For example, if both signs have interior rank three with every triple independent, the first five interiors add 16 each. The sixth and seventh add at least 15 each. The combined projection rank on the interior coordinates is at least 110. With every quadruple independent it is 112.

## From a missing pivot to a mixed difference

Fix a character. Let $C_i$ be its pullback in the corresponding setup entries, as a function of the digits of $Y_i$. Given z and Y, the output is linear in the remaining tape. Its character average vanishes unless the concatenated pullback belongs to P. This follows by averaging over the observation kernel. Since its support is in K, its restriction to S must lie in the projected $W_s$ on both signs.

On sign s take equations for the projected space and retain an independent basis of their coefficients on j. Its size is $k_j-r_s(S)+r_s(S\setminus\{j\})$ by projection and rank-nullity. The resulting necessary equations over both signs have the form
$$
                 F(Y_j)+\sum_{a=1}^d G_a(Y_{\text{group }a})=0.
$$
The target matrix in F has full row rank separately on each sign. These are simultaneous vector equations. The coefficients can depend on z. They do not depend on the chosen values of the products.

Average this test over the characters of its vector codomain. For each such character apply the additive section proof of `residualrank/cubes.md`, using the d group projections. Each section translates the target arbitrarily while preserving its own group. Jensen and character orthogonality bound the $2^d$-th power of the hit probability by
$$
 \Pr\left[\sum_{D\subseteq[d]}(-1)^{|D|}F\left(y_0+\sum_{i\in D} y_i\right)=0\right],
$$
where the $d+1$ inputs are independent uniform vectors on the raw target. This argument uses no union over the equations. The original output character may be held fixed throughout.

## Scalar digits

Put $Q=2^{32}$, $q=Q-99$. Let $A_d$ be the upper bound below on the largest point mass of the alternating sum of all eight hexadecimal digits on a uniform scalar d-cube. Translate the basepoint of the cube and add constants to each digit to work on the canonical interval $[99,Q)$ of ordinary digits. This is the same interval as `law/prefix.hpp`. All alternating sums can be viewed as integers, using their short ranges. A fixed target for that sum has probability at most the mass at zero, since its finite Fourier coefficients are Gowers powers and therefore nonnegative.

For $d=2$ the four vertices form a parallelogram. Equality of the two sums of digit vectors implies the field equation automatically. Counting independent digit positions gives
$$
 A_2=(Q/q)^3 p_2^8,\qquad p_2=(1^2+\cdots+16^2+15^2+\cdots+1^2)/16^3.
$$

For $d=3,\ldots,6$ use $p_d$ from `residualrank/cubes.md`, the probability of a zero alternating sum for one digit modulo 16 read as an integer. At each level the probability of any prescribed alternating sum is at most $p_d$ even with arbitrary fixed additive carries at the vertices before reduction modulo 16. This follows from the same reflection proof there, followed by averaging over integer frequencies. A constant target only introduces a phase of modulus one. The checker recomputes $p_d$ by step sign changes and permutations.

Write the two opposite faces with independent basepoints in $[99,Q)$ and $d-1$ shared independent steps in $[0,q)$. Pad all $d+1$ inputs to independent uniform integers in $[0,Q)$ at an eventual cost of $(Q/q)^{d+1}$. For any vertex on the true inputs its representative is the ordinary sum of its basepoint and chosen steps, less q times its wrap count. To extend this formula to the padded grid, increment the count at each threshold $99+\ell q$ for $\ell\ge1$. This agrees on all true inputs.

At depth m let $h=16^m$. Expose the quotient of each input by h. A vertex using c inputs has a possible sum interval starting at h times its coarse sum and extending upward by $c(h-1)$. Call it ambiguous if the wrap count is not constant on this interval. The two faces' basepoints alone never wrap. For $3\le m\le7$ there is at most one threshold in a vertex interval. A threshold has the form $\ell Q-99(\ell-1)$ with $1\le\ell\le d$, and $99d<16^3$. If a threshold is crossed, the coarse sum modulo $Q/h$ lies among its last c residues. Indeed the starting point is a positive multiple of h below $\ell Q$ and at most $c(h-1)+99(\ell-1)<(c+1)h$ below it.

Two distinct coarse vertex sums are independent uniform modulo $Q/h$. For distinct faces use the two basepoints. On the same face use its basepoint and a step in the symmetric difference. Thus the chance of at least two ambiguous vertices is at most
$$
 e_m=\min\left(1,\frac12\left[(2^{d-1}(d+1)-2)\,16^{\max(3,m)}/Q\right]^2\right).
$$
Here the factor in parentheses before the power of 16 is the sum of c over the nontrivial vertices. Use the depth-three bound also for depths one and two since ambiguity persists on larger intervals.

Choose the largest $m\le7$ leaving at most one ambiguous vertex, or zero if none. Conditional on that choice and all exposed quotients at that depth, the lower m digits of all inputs are still independent uniform digits. Indeed the decision uses only these quotients and coarser ones. For a prescribed alternating sum the wrap count of the one remaining ambiguous vertex is determined if possible. The alternating sum of the unwrapped ordinary sums vanishes for $d\ge2$. The prescribed lowest digit thus determines the signed sum of the wrap counts modulo 16 because q is odd. The ambiguous count has at most two consecutive possibilities.

With the wrap counts fixed, test the m low digits from least to most significant. Earlier digits and fixed wrap counts only add vertex carries. Two independent base digits with shared steps are the same uniform digit cube as a single base digit with one further independent step. The conditional bound is $p_d^m$. For m zero use one. Since the probability of selecting depth less than k is at most $e_k$, the bound after padding is
$$
 A_d=(Q/q)^{d+1}\left(p_d^7+\sum_{k=1}^7(p_d^{k-1}-p_d^k)e_k\right).
$$

## Combining pivots on the two big signs

Each target entry contains all eight planes of 256 words by the width 256 in `law/prefix.hpp`. On the mixed cube the words have independent alternating digit vectors. Apply the original linear packing, the small multiplication pullback and the big component projection to these vectors.

On each sign, a prescribed projected entry costs probability at most $A_d^{128}$.

* If both small components of the character are active, undo the invertible small multiplication and packing. Both commute with combining the two halves of the big entry because their operations repeat in the two halves and are linear over the prime field. Each resulting coordinate gives $a+\eta b$ for a low digit difference a and a high digit difference b of the same word, with $\eta^2=-1$. This determines both integers by shortness.
* With one small component active, undo its multiplier and the three-coordinate change from `frequency/argument.md`. This pairs j with $j\mathbin{\mathrm{xor}}64$ in the raw 128-word group on every digit plane, as checked in `raw_mates.py`. The big projection gives
  $$
                   a+\sigma b+\eta(c+\sigma d'),\qquad
                    \sigma^2=\eta^2=-1 .
  $$
  Here a and c are the low and high differences of one word and b and $d'$ those of its partner. Hold the first word fixed. Shortness determines both differences of the partner. The four pairs of digit levels recover the partner's full eight differences. Thus there are 128 independent tests. When **both** big sign values are prescribed, first undo the big projection and use small-pair shortness. All 256 words are then determined in this case as well.

For shortness each alternating digit difference has absolute value at most $15\cdot2^{d-1}$. Equality of two encodings implies the sum of squares of the corresponding changes is divisible by q, but $2(30\cdot2^{d-1})^2<q$.

Reduce the matrices on j by row operations on each sign. While some column is nonzero in both remaining systems, use it as a pivot on both and clear it from both systems. At termination the residual systems use disjoint sets of columns. Choose ordinary pivots in each. Hold all other words fixed, solve first for these disjoint pivots and then for the common pivots. For the probability bound one may reveal all the words in a solved entry before proceeding. A single pivot costs $A_d^{128}$, and a common pivot costs $A_d^{256}$. This proves the joint bound $A_d^{128R}$ on the mixed cube. Taking the $2^d$-th root proves the table.

## Charge

Run `python3 cube_forward.py`. The output in `cube_forward.log` uses only integer and rational arithmetic. For each z choose any successful test before reading the output. The same bound holds if the test is chosen separately for a fixed character. Use the full polynomial majorant of `residualrank/README.md` on the chosen fibers, with the stated Fourier norm below $2^{94}$. For weights adding to at most one, a sum over ten physical rows and the $251/250$ early selection factor costs below $2^{-28}$. There is no union over characters, masks, projections or orders in this mean bound.
