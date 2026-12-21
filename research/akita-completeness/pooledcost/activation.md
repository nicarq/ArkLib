# An active opening improves the expectation

With the same assumptions as [the physical comparison](centered.md), the original expectation is at most **12.355084543**. This step uses the fresh E1 point and the uniform local image comparisons of [carry/next.md](../carry/next.md) for blocks 12, 13, and 19 through 22. None of these blocks contains a split or residual cell. The argument has no hypothesis on which columns are active in a given input.

Use the [corrected radix-eight response](../reference/model.py#L42) in the staged model. The archived history code alone still uses the earlier radix at L0. The [recursive opening](../independent/sources/akita-prover/src/protocol/prove/suffix.rs#L552) uses the [packing coordinates](../independent/sources/akita-types/src/subring_coefficient_packing.rs#L67) and [coefficient weights](../independent/sources/akita-cpu-backend/src/arithmetic/coefficient_packing.rs#L153). Freeze S1 before drawing the fresh, independent, uniform $K$ coordinates of the ideal E1 endpoint. This assumption is used only for zero counting. A local image comparison conditions on its own observations, which can be much less information.

## Selecting an active block before the setup

The all-zero table gives $D=0$ by [zerorow/README.md](../zerorow/README.md). Otherwise choose any nonzero column of the root digit matrix before the experiment. By [fifteen/argument.md](../fifteen/argument.md), section “Root conditions that suffice,” the probability on the raw L0 draw that the response passes and vanishes on that column is at most $2^{-128}$. One nonzero short entry is a unit. At fixed other masks the equation determines at most one value of its unfiltered 128-bit mask.

On any other raw pass choose the first nonzero radix-eight response slot there. Its $S_1$ row $c$ belongs to $0,\ldots,59$ since the 2,560 responses use six slots apiece and there are 256 slots per row. This row depends only on the fixed input and L0 masks. Use the following rule.

* For $c<32$ take block 12.
* For $32\le c\le59$ take block 13 and block $b=\lfloor(15808+128c)/1024\rfloor$, which lies in $19,\ldots,22$.

The first chosen block contains the entire E1 partial of row $c$ by [carry/next.md](../carry/next.md) and [moving/history.hpp](../moving/history.hpp). By [moving/points.hpp](../moving/points.hpp) in `nextPartials` and [jointcost/normals.md](../jointcost/normals.md), a scalar entry of the E1 extension vector is a polynomial of degree at most 12 over $K=\mathbb F_{q^4}$. Select any nonzero coefficient in row $c$, at position $h$ within the row and exponent $16j+i$. Boolean choices of the eight position and four lane coordinates select it at vector entry $j$. Thus this polynomial is nonzero. By zero counting over the fresh endpoint, the probability the partial vanishes is at most $12/q^4$. This uses no randomness in the request's ordinary query. An extension entry that survives cannot vanish in all four basis arrays after digitization and invertible packing.

If a second block is chosen, it contains the first half of $T_1[c]$. This half consists of 1,024 field words whose digit slots occupy the first 64 of the row's 128 small entries starting at $15808+128c$. A nonzero short entry makes that $T_1$ product uniform before setup observations by [carry/argument.md](../carry/argument.md). The vanishing probability of this half is $q^{-1024}$. This is a marginal calculation and does not condition on any other image. Thus the additional selected exceptional mass, including L0 cancellation, is at most
$$
 1.003291\left(2^{-128}+12/q^4+q^{-1024}\right)<2^{-90}.
$$
The uniformity exceptions for $T_2$ are already included in the old $2^{-76}$ reserve. Indeed [exterior/argument.md](../exterior/argument.md), section “Which images are covered?”, gives the ten-output law within each of these blocks on the local fibers used for the whole groups. The rule above depends only on the L0 candidate, which is fixed before that comparison.

## Subtracting a guaranteed part of the allowance

Keep the second ratio $r$ in [the physical comparison](centered.md) and put $C=800000000$. Give each selected whole cell a cap $l=C/80$ if one block is chosen or $l=C/160$ otherwise. Its saving is
$$
 A_i(t)=\min\left(l,\left\lfloor\psi_i(t)-(p_i(t)-a_i)_+/r\right\rfloor\right)\ge0 .
$$
Write $A$ for the sum of these savings. On any actual assignment $0\le A\le C$ and the previous numerator bound sharpens to
$$
 x_D\le\frac{\alpha}{g}\big[B+r(V-F-A)+H\big].
$$
Indeed, on each chosen cell we have retained its positive part in full even when the zero convention applies. The previous multiplier argument with $v_*+A$ replacing $v_*$ works for the entire interval $0\le A\le C$ because the endpoint checks hold at $C$. Hence
$$
 D\le\frac{5\gamma}{g}\big[S-d(v_*+C)+d(C-A)+dH/r\big].
$$
The constant is positive. The shortfall $C-A$ is the sum of nonnegative terms $l-A_i(t)$. This permits the upper comparison under first-passing selection with no lower bound on the probability of a pass.

On the good reached set, bound each shortfall by dropping all restrictions unrelated to its group, keeping the choice made on the raw L0 draw. At that fixed draw use only the relevant block's marginal and pay $(2^{32}/q)^{1280}$ for its field-to-digit density. Sum the grid means for the chosen blocks. Maximize over the five possible choices before averaging over L0, so there is no sum of five separate maxima. With the earlier selection factor $1.003291$ the total expected shortfall on this set is at most $288698328$. The split excess $H$ uses its old estimate, separately. Pay the deterministic bound on the two exceptional events. This gives the stated ceiling by [activation.py](activation.py), run with `python3 -B activation.py /path/to/prices.json` beside `certificate.py`. The sampler correspondence and local comparisons are written arguments.
