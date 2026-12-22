# A uniform ordinary compression product at any root rank

Fix the admitted root, its ordinary query and independent early coins before drawing the [one reused uniform setup](../../historymass/README.md#experiment). Work before any stopping or selection. The result concerns the honest L0 work on the 73,231-byte schedule.

For a single active slice b of 128 consecutive root rows, reveal the corresponding 128 entries of $T_0$. Except on observation mass less than $2^{-199}$, **all 511 coefficients** of the ordinary product $B_{0,b}$ are jointly uniform on this fiber. Thus the 256 reduced coefficients and the 255 unpadded high coefficients are independent uniform field words there. This is the invertible change $(u,v)\mapsto(u-(v,0),v)$. The next coefficient is fixed at zero.

One can reveal d additional *fixed linear observations over the big ring* together with those 128 rows. For $d=0,\ldots,6$ replace 199 by $199-24d$. The loss on the original fibers is a property of their observation value. The theorem makes no assertion of simultaneous independence between different slices. The union of eight separate local rank failures has mass less than $2^{-196}$ when d is zero. Even there the conditional law for one output is on its own fiber. Do not condition on the whole good event to use it.

The [reduced comparison](../coupled/side/digits.md#why-one-b0-output-is-available) retains a much smaller error for the reduction alone. The new comparison allows the **quotient** to be used with those bits and gives a [conditional mean tail for 16 channels](channel.md). It does not by itself bound the probability of the response test.

## Read positions and independent inputs

Let $q=2^{32}-99$, $F=\mathbb F_q$, $R=F[X]/(X^{2048}+1)$. Use $U\in R^{2560}$ and $T_0=MU$ as in [the row calculation](../../shifts/argument.md). For row $i$ within the slice, $0\le i<128$, each image has eight consecutive groups of 256 words. The multiplier at setup tap $88i+11j+k$ is its group j, digit k, $0\le j<8$, $0\le k<11$. Each tap is 256 consecutive coefficients of the setup. Thus the 11,264 taps are disjoint and fill 1,408 big slots. This uses [digits](../../law/prefix.hpp#L11) and [the actual product and quotient order](../../moving/history.hpp#L114). A missing row gives zero multipliers.

Write $K_+,K_-$ for the two field components of R, with $X^{1024}=\pm\iota$ and $\iota^2=-1$. Use the [short-unit calculation](../../carry/argument.md#local-linear-observations). The component ranks of the chosen 128 rows have maximum $1\le t\le128$. In the larger component choose t independent rows and number them starting at one. Their t image components are independent uniform field elements. Row one is nonzero in the other component too, so its other component is also uniform and independent of the first t. In fact the entire image vector in this other component is independent of the larger component.

Take row one in full and the **first 1024 words** of each of the remaining chosen rows. These $1024(t+1)$ words are independent uniform before conditioning. To see this, freeze the smaller component. Adding its known contributions and dividing by two sends the other $t-1$ uniform field elements bijectively to the required first halves. Their joint law is unaffected by the frozen component or by either component of row one. Unfreeze to recover the full uniform first row. Any additional observations are forgotten for this marginal calculation.

Enlarge just those words to the centered $2^{32}$ grid, at density
$$
 \rho=(2^{32}/q)^{1024(t+1)}<1.004 .
$$
The [balanced decomposition](../slots.md#a-single-field-word) gives ten independent uniform lower digits in $[-4,3]$ per word. Given these, the top digit is uniform on a translate of four consecutive values, independently across words. Indeed if r is the value given by the lower digits, the four values are $-2,-1,0,1$ shifted by $1_{r<0}$. This gives $40(t+1)$ lower and $4(t+1)$ top taps.

## The linear condition for a lost direction

Let W be the scalar row space of all observations, including the extra d if used. On an observation fiber the target is linear in U because all its multipliers are known. Failure of surjectivity on the kernel gives a nonzero scalar direction $c\in F^{511}$ whose pullback lies in W, by [rankLoss](../../shifts/Fiber.lean). At each tap the pullback is
$$
 H(c)x,\qquad H(c)_{ij}=c_{i+j}\quad(0\le i,j<256)
$$
on the corresponding multiplier x. Put $L=\operatorname{im} H(c)$ and $h=\dim_F L$. Thus $1\le h\le256$ and the pullback belongs to $A=(L^8)^{1408}$ with zeros elsewhere.

The dimension of $W\cap A$ is at most $8(t+d)h$. Indeed W has component dimensions at most $t+d$ over the two fields. This follows by identifying the dual of each field with itself using a fixed nonzero scalar functional of the product. In each sign at most $t+d$ big positions determine any vector in its projection of W. In coefficient dual coordinates the transformation takes scalar linear combinations of the first and last 1024 coordinates at each big position. Thus each such pivot lies in $L^4$ in these coordinates. The change to a field dual is invertible and the two pivot lists together determine the vector. See [the repeated-image argument](../../quotientmix/rank.md#how-much-of-a-hankel-pullback-can-fit). Only the rank of the observations is used here, with no tail condition.

**Intersect before projecting.** Project $W\cap A$ onto just the chosen taps above. Call that projection V and the dimension of its further projection to lower taps u. Write $v=\dim V-u$. For fixed c the lower grid maps onto the lower copies of L as an F-linear map on the ambient space. The fraction hitting the required subspace is at most
$$
 8^{u-40(t+1)h}
$$
by [SliceGrid.pullback](../pool/modules/SliceGrid.lean). For any such lower reading, the top images must belong to one affine translate of a subspace of dimension v. The top alphabet is allowed to depend on all lower digits. The linear map onto the top copies of L is surjective, so the inverse image is affine of dimension at most its kernel dimension plus v. [SliceGrid.section_bound](../pool/modules/SliceGrid.lean) applied to the differences gives a fraction at most $4^{v-4(t+1)h}$. If empty, the bound still holds. Since $u+v\le8(t+d)h$, multiplication and restoration of the density give
$$
 \Pr[\text{this pullback is in W}]
 \le 1.004\cdot 2^{-[128(t+1)-24(t+d)]h}
 \le 1.004\cdot 2^{-(232-24d)h}.
$$
Using only the lower taps would give 216 in place of 232 for d zero. The Lean proofs are the grid counts. The identifications of the linear maps and their ranks above are written arguments.

## Counting directions without a full-rank hypothesis

Here is an elementary count for $H(c)$ of size n, with $2n-1$ data. For $h<n$ let r be the largest size of an invertible leading square, allowing zero. For $r>0$, the first $2r$ entries determine the order-r recurrence extending those entries. Solve for the dependence of column r on the first r columns in the first r rows and continue this relation at all shifts. The resulting Hankel matrix has rank r, since every later column is in the preceding span and the leading square is invertible. For r zero use the all-zero extension.

Let k be the first discrepancy, or $2n-1$ if there is none. Necessarily $k\ge 2r$. If $k\le n+r-2$, take the leading square of size $k-r+1$. Its first r rows and columns match the extension. Eliminate the invertible leading block. The Schur complement equals the discrepancy matrix on the remaining indices, since it vanishes for the extension. It is zero before its anti-diagonal and nonzero everywhere on that anti-diagonal. This contradicts the choice of r. Hence $k\ge n+r-1$. The first r rows and columns now match on the full square. The same elimination leaves only a bottom right square of size $2n-1-k$, again invertible by its anti-diagonal. Consequently $h=r+2n-1-k$. The first $2r$ and final $h-r$ data suffice for the given r.

There are at most $\sum_{r=0}^h q^{h+r}\le q^{2h}q/(q-1)$ words of rank h. The upper bound also covers $h=n$ by the total word count. Scale by $1/(q-1)$ since nonzero multiples yield exactly the same test. With $B=232-24d$ put $x=q^2/2^B<1$. The rank loss is bounded by
$$
 1.004\,\frac{q}{(q-1)^2}\frac{x}{1-x}<2^{-(199-24d)}.
$$
On all remaining fibers uniformity follows by translation in the observation kernel.

[The exact computation](hankel.py) checks these margins and all tap addresses. As an independent small check of the count it enumerates all 106,000 words for $(q,n)=(2,7),(3,5),(5,4)$, including zero, and computes rank by elimination. The [log](hankel.log) gives the histograms. These finite examples are checks on the argument above.

## Placement in the next response

In S1 row 109, the quotient's eleven chunks start at chunk $8\cdot140+3+11b$, measured from the row start in units of 256. The [assembly](../../moving/history.hpp#L142) has $(256+2048)11$ scalar positions before them in the suffix beginning at slot 128. Each active slice gives at least six successive chunks in one big slot, including at least five lower digits. Its 255 genuine coefficients are uniform on the stated local fibers. Each digit plane has a final zero from padding. For a nonnegative test depending on that slice alone, conditional on its local observations, use the independent centered word grid on those 255 positions at cost $(2^{32}/q)^{255}$. One may also use the 256 reduced words jointly at cost $(2^{32}/q)^{511}$ overall. Other dependencies must first be removed by a valid bound.
