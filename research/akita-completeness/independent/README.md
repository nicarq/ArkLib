# Independent check of the L4 prefix

The [paper-model construction](../reachability/prefix.md) survives this check. Its conditional chance of passing a fresh L4 response test is at most **1.8318%**. This is an upper bound for a prescribed exceptional prefix. The [planner's 2.5% calculation](../refs/response_model.rs#L32) depends on a source-energy premise. The construction shows why that premise cannot be imposed on every prefix of the selected profile without further justification. It does not refute [Akita, Theorem 10.9](https://eprint.iacr.org/2026/1983#page=73), which averages over histories.

## Independent parts of the check

[model.rs](model.rs) reconstructs the four transitions directly from the root and one shared table in [coins.json](../reachability/coins.json). [audit.py](audit.py) reads dimensions from the pinned 30-variable schedule, constructs the challenge vectors and verifies the resulting Gram sums. Neither program calls the old Python folding or Gram implementations. The old digest and sums enter only after execution. [The record](verified.json) agrees byte for byte on all 1,780 known L4 polynomials and agrees on all three aggregate Gram quantities. Earlier B images vanish. The B image at L3 has 256 nonzero coordinates, so it is important to allow the final compression suffix to be nonzero.

The harness compiles the [upstream packing function](sources/akita-types/src/field_reduction.rs#L362) read from a file pinned by SHA-256. The only supported subfield parameter pair in the stub is $(128,4)$. The error type and input harness are local. This is a coefficient replay using one upstream function. There is no full prover execution, independent human review or concrete hash seed. In particular the [paged SHAKE expansion](sources/akita-types/src/proof/setup.rs#L24) does not follow from a support argument about independent ideal addresses. The preserved source snapshot is from [revision b5cd0fb](https://github.com/LayerZero-Labs/akita/tree/b5cd0fb1736bcbfc7ce39d4f96d4a19095471f96). The [challenge family branch](sources/akita-params/src/layout/params/precommitted.rs#L482) and [schedule checks](../extension/bounds.py) distinguish the first four unfiltered draws from the L4 filtered draw.

Both computations use the same interpretation of the schedule, coefficient ordering and ideal model. In particular they require the specified ordinary and tensor evaluation coins, nonzero final factors, zero early opening and compression inputs, and fresh challenge tapes as explained in the [prefix analysis](../reachability/prefix.md). Neither calculation establishes that these choices are realized by the concrete transcript implementation.

## Two numerical bounds

Use the projection onto positions 0 through 243 of each block. Write $x$ for the contribution of the seven known blocks, $y$ for the eighth, and $U=\|x\|^2+2\langle x,y\rangle$. Passing implies $U\le S=776026197$. The omitted squared norm is nonnegative. Freeze the prior history including all compression bits. Use independent, negation-symmetric challenges conditional on successful tuple construction, and the accepted fraction $\alpha\ge12/25$ from [Table 12](../refs/akita.pdf#page=155). The argument here requires no refined covariance estimate.

For the diagonal Gram blocks let $O_i$ be the sum of squared off-diagonal entries. The unfiltered variance of the diagonal quadratic form is $D_i=2\cdot31\cdot30\,O_i/(128\cdot127)$ by the random support and independent signs. Conditioning on the filter costs at most $D_i/\alpha$ in second moment about the old mean. Cauchy–Schwarz with the normalized filter indicator bounds the absolute shift in that mean by $b_i=\sqrt{(1/\alpha-1)D_i}$. Summing separate upward integer bounds gives 10,832,795. The known source energy is 30,141,300 and the distance from the old mean to the cap is $g=31\cdot30141300-S=158354103$.

As in the [variance argument](../reachability/prefix.md), independent whole-block sign changes remove mixed covariances. The sum of the diagonal second-moment bounds and the cross-term bounds is $V=406067858766634$, using the eighth block energy at most 46,080 and the known operator norm squared at most 34,097,478.

* With the old mean as center, the second moment is at most $V+\sum_{i\ne j} b_i b_j$. The diagonal second moments already include the individual squared biases. Dividing by $g^2$ gives an upper probability below 1.9702%.
* With the actual mean, $\mathbb E U\ge923547505$ and $\operatorname{Var} U\le V$. Cantelli gives $V/(V+(923547505-S)^2)=203033929383317/11084302086398749<0.018318$.

Both bounds hold conditional on successful challenge construction. Allowing the pool to fail only decreases admission. For fresh independent retries the chance of exhausting 4,096 attempts at this particular prefix exceeds $0.981682^{4096}>2^{-110}$. This says nothing by itself about the probability of reaching the prefix.

Run the [local replay](../extension/replay.sh) from the research root with Bash. The [new class bounds](../extension/notes.md) explain how this prefix can be covered by an average-case result.
