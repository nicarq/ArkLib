# Retaining at most one evaluation of each B0 product

This calculation is for block 15 when both large ranks of M are 1,024. Fix the earlier setup-independent coins on a passing L0 proposal. Denote the ordinary width-256 B0 products by $B_i$, $0\le i<8$. Keep their 511 possible coefficients in each band. Use [the actual order of the measurements](../../fifteen/argument.md#the-two-raw-readouts) and [the same short-digit rank bound](../strips/repair.md#counting-actual-digit-solutions).

## The linear space before the ordinary measurements

On the first 1,408 big addresses protect the first 32 and the 64 addresses of the target a. This leaves at least $1408-96$ addresses per sign. Allow lifts on the remaining 1,152 addresses to preserve $T_0$. In the two field factors together this costs at most 2,048 dimensions over those fields. Keep the first five whole T1 products as well. Their multipliers are fixed by the L0 coins, are supported on the first 256 addresses and cost at most ten further field dimensions. This gives a space $K_0$ of variations whose projected dimensions sum to
$$
 s\ge 2(1408-96)-2048-10=566.
$$
After imposing A0 and ordinary D0 as in [the earlier layout](../strips/repair.md) we have a subspace K of scalar codimension at most $d=2047+511=2558$ inside $K_0$. These choices depend on the fixed data, before sampling the setup.

For $\theta\in F$ let $p_\theta=(1,\theta,\ldots,\theta^{255})$ and $\ell_\theta=(1,\theta,\ldots,\theta^{510})$. At infinity take the last coordinate vector in each case. A nonzero rank-one Hankel matrix on a band has a functional proportional to one of the $\ell_\theta$, by [the rank-one argument](../centered/repair.md#replacing-b0-in-a-single-marginal). Let $P_\theta$ be the linear map on U recording the $p_\theta$ dot product with each of the 11,264 width-256 chunks in the first 1,408 big addresses.

On $K_0$ each $P_\theta$ has rank at least $4s$ and two distinct such maps together have rank at least $8s$. Indeed in the dual the free coefficient vectors on each chunk range over the line spanned by $p_\theta$ or the plane spanned by the two distinct vectors. The four copies in each big sign and projection onto free coordinates work exactly as in [the scalar rank argument](../strips/repair.md#dimensions-available-for-b0). Call an evaluation special if its rank on K is below 600. There can be at most one since $8s-d\ge1970>1200$.

## Substitution on the original law

If no evaluation is special, substitute all the $B_i$. Otherwise also preserve $P_\theta$ for the special evaluation, a further loss of at most 600 scalar dimensions on K. In each band keep $\ell_\theta(B_i)$ and substitute a fixed system of 510 complementary coordinates. This means completing $\ell_\theta$ to a basis of linear functionals before the draw. The kept evaluation is determined by $P_\theta$ and $T_0$ because
$$
 \ell_\theta(B_i)=\sum_{j=0}^{11263} P_\theta(U)_j
       \sum_{w=0}^{255}p_\theta(w)\,d_{i,j,w},                       \tag{1}
$$
where the $d_{i,j,w}$ are the radix-eight digits multiplying setup chunk j in band i. This identity is the ordinary product evaluation, including the top coefficient at infinity.

To see the cost of substitution, condition on $T_0$. Rank failure means that some nonzero tuple of functionals in the substituted coordinates has its tape pullback zero on the chosen variations. Write r for the maximum Hankel rank of this tuple. The pullback is linear in the formal digit variables. For $r\ge2$ it has scalar rank at least $4rs-d-600$ by the cited argument. For $r=1$ with no special evaluation it has rank at least 600, by keeping just one nonzero band. In the special case every nonzero band in this tuple has a rank-one evaluation different from $\theta$. Its restriction to K together with $P_\theta$ has rank at least $8s-d$, and the extra restriction to $\ker P_\theta$ therefore leaves rank at least $8s-d-600\ge1370$.

The full-rank input gives the independent native-word grid before the restriction test. Apply the [ordered pivot count and Hankel count](../strips/repair.md#counting-actual-digit-solutions), including the density factor. The resulting raw loss per target is at most
$$
 4 q^{16}4^{-600}+4\sum_{r=2}^{256}q^{16r}4^{d+600-4rs}<2^{-680}.
$$
This is checked in [transfer.py](transfer.py). The test depends on $T_0$ and fixed maps alone. On success, conditional on $T_0$ and all the protected information including $P_\theta$ when present, the coordinates to be substituted are independent uniform field values by translation on the affine fiber. The earlier binary chains read only the protected first 32 addresses. All inputs to the block are therefore preserved by this comparison. For a nonnegative price drop the success restriction on the substituted law and pay the failure on the clipped original charge.

Use the whole fifth early product only to establish the comparison. In the substituted law the block itself uses just half of that product. We will need only those 1,024 words when counting the later linear observations.
