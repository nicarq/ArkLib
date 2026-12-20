# Averaging two aligned interiors with a shared constraint

Let $I$ be uniform on $F^{2048}$ on the affine law of a [T1 window](../reverse/README.md#tests-before-observing-the-target), after fixing all its active target entries. Let $J=cX^j I+b$ in $F[X]/(X^{2048}+1)$ with $c\ne0$. Suppose all other varying phases depend on $I$ through a linear map with kernel $K$, up to offsets and an additional arbitrary linear phase. Extra coordinates independent of $I$ may be fixed. If $K$ has 600 independent scalar coordinates in at most three cyclic intervals, the mean absolute bias is below $2^{-105}$. This is for one physical output and one fixed nonzero character, with the choice of $I,J,c,j$ and pivots included.

## Projecting the product

Regroup the phases on $I,J$ and the linear phase into $\prod_i H_i(I_i)$, with
$$
 H_i(x)=h_{a_i}(x+u_i)h_{b_i}(c_i x+v_i)\psi(t_i x),\qquad c_i=\pm c .
$$
Here $b_i$ is the octet at the permuted position. Take the [scalar supremum](blocks.md) for $A_{c_i}(a_i,b_i)$. It bounds every normalized Fourier magnitude of $H_i$ independently of the offsets and linear term.

Average over cosets of $K$, then use Cauchy–Schwarz. The squared absolute bias is at most the squared norm of the coset average, which is
$$
 \sum_{\xi\in K^\perp}\prod_i|\widehat H_i(\xi_i)|^2 .
$$
For an independent coordinate set $P$ on $K$, a frequency in $K^\perp$ is determined by its restriction to the complement of $P$. Indeed the difference of two such frequencies would be supported on $P$ and vanish on every vector there. Bound the factors on $P$ by their suprema and sum the others over every frequency. Parseval gives one at each discarded coordinate. The absolute bias is at most
$$
 W=\prod_{i\in P} A_{c_i}(a_i,b_i).
$$

## Taking the mean before selection

On the original setup the two octets in each factor belong to distinct interiors. Each is uniform, and they are independent of one another. Each independent setup input occurs in at most two factors by the [raw packing](../monomial/README.md#how-the-setup-enters). For a fixed choice of indices and scalar, apply the [two-use Cauchy–Schwarz bound](../monomial/Reuse.lean) to $W^8$. By [the two-carry estimate](blocks.md),
$$
 \mathbb E W^8 \le \prod_{i\in P}\left(\mathbb E A_{c_i}^{16}\right)^{1/2}
 \le (19/25)^{4|P|}.
$$
Use the bound on the chosen event before dropping its indicator. There are at most 42 ordered row pairs and $2048(q-1)<2^{43}$ multipliers. The [three-interval count](../interiors/ranks.md#three-cyclic-intervals-of-pivots) is below $2^{58}$. The maximum thus has mean at most
$$
 (42\cdot 2^{43+58}(19/25)^{2400})^{1/8}<2^{-105}.
$$
No joint distribution of the offsets or the observed coefficients on the selected fiber is used in this last step.

The [rank-two application](../interiors/two.md) supplies the coordinate set. Run `bash jointline/check.sh` from the research directory for the arithmetic and independent direct sums. These are written proofs for the unchanged one-proposal law.
