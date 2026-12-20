# Cancellation from groups of rows

Consider one of the 36 residual positions of the [six T1 windows](../affine/README.md#rank-after-fixing-a-target). Fix the single-proposal coins, local observation $z$ and active target entries $U_K$. Use the resulting uniform affine law of the earlier products. The cost below integrates over the **original** setup later. We never assume the multipliers are fresh given these observations.

## A test on linear maps

Choose some retained scalar words as a target. Split the other retained words into $d$ groups. For each group separately require that the target can vary over its full scalar space while that group stays fixed. Check this using the linear directions alone. Empty groups are allowed if the target is onto. We use three choices.

| Target | Number of words | Groups allowed | Mean absolute bias below |
|---|---:|---:|---:|
| [Half the positions of an endpoint](split.md) | 512 | 3 | $2^{-194}$ |
| A retained endpoint | 1,024 | 5 | $2^{-131}$ |
| A whole interior | 2,048 | 6 | $2^{-124}$ |

For the last two rows one can keep products together. For an endpoint it suffices that on **either** component its row is outside the span of the group. The component can change with the group. For an interior require independence from each group on **both** components. For the first row the choice of positions is one of the ten fixed sets in [the split argument](split.md). The mean in the table is for a fixed position, target and output character, with zero charge where that test is unused.

Fix a nonzero additive character supported on at most twelve of the 128 output words. Its phase on the affine space is
$$
 f(Lx)\prod_{i=1}^d g_i(x)
$$
for uniform $x$ in the direction space. Here $L$ is the target projection and $f$ includes its affine offset. Each other group contributes a function of absolute value one. For each $i$ there is an additive section $r_i$ with $Lr_i=1$ and $g_i(x+r_i t)=g_i(x)$, by choosing preimages of a basis in the kernel of that group's projection.

Write $M_d(f)$ for the $2^d$-th power of the Gowers uniformity norm. Use $M_1(f)=|\mathbb E f|^2$ and $M_{d+1}(f)=\mathbb E_t M_d(\Delta_t f)$, where $\Delta_t f(x)=f(x)\overline{f(x+t)}$. For the conditional bias $b$,
$$
 |b|^{2^d}\le M_d(f).
$$
[`product_bound`](Derivative.lean) proves this. Average over a translation by $r_i t$, apply Cauchy–Schwarz in $x$ and expand. Differencing removes $g_i$. Every other group retains its own section for its derivative. Jensen and induction give the result. There is no count of partitions, directions or offsets.

## One digit in an additive cube

Put $Q=2^{32}$ and $q=Q-99$. Each target word contributes a phase $h_a(s)=\psi(a\cdot\operatorname{digits}(s))$ for a nontrivial field character $\psi$. For a uniform $a\in\mathbb F_q^8$, character orthogonality gives
$$
 \mathbb E_a M_d(h_a)
 =\Pr\left[\sum_{S\subseteq[d]}(-1)^{|S|}
    \operatorname{digits}(x_0+\sum_{i\in S}x_i)=0\right].
$$
The $x_i$ are uniform independent field words. Digit equality is over the integers since $15\cdot 2^{d-1}<q$. Translation of the input and adding constants to the digits have no effect. By the [canonical interval](../excess/argument.md#the-digit-spectrum) the digits can be read as ordinary hexadecimal digits of $99+x$ for $0\le x<q$.

Define $p_d$ by the same alternating-sum test on **one** digit, using independent uniform $b_0,\ldots,b_d$ modulo 16, with vertex values in $0,\ldots,15$. Even if each vertex has a different fixed additive carry before reduction modulo 16, the probability is at most $p_d$.

Here is a proof of the carry bound. Test equality by averaging the exponential with integer frequencies modulo $16\cdot2^d+1$, larger than any possible absolute sum. At a fixed frequency the vertex functions are translates of the same phase on the cyclic group of order 16. The absolute value of the mixed cube average is bounded by the product of the Gowers norms of its vertex functions. To see this directly, separate the two faces in any direction. Given the other steps, the two basepoints are independent and uniform. Cauchy–Schwarz in the other steps bounds the absolute average by the geometric mean of the two averages obtained by reflecting one face onto the other, with the alternating conjugations. Repeat along all directions. Previously reflected directions remain reflected. This leaves constant-function assignments across vertices, one per original vertex, each with its original function and the cube conjugations. All diagonal averages equal the same $M_d$ by translation invariance. Averaging that bound over frequencies gives precisely $p_d$.

[The exact count](cubes.py) uses permutations and sign changes of the steps. Negating a step exchanges its two faces after a basepoint translation. [The independent count](controls.py) sums squared histograms of the lower-order differences.

## Passing from four digits to the prime field

Use a finite coupling. Take independent uniform $v_i$ on the grid of step $1/(q16^4)$ in $[0,1)$, and $x_i=\lfloor qv_i\rfloor$. Write $v_S$ for the fractional part of $v_0+\sum_{i\in S}v_i$ and $x_S$ for the field sum taken in $[0,q)$. The ideal digits of a vertex are the first four hexadecimal places of $v_S$.

For any $j\le4$, condition on all the remainders $\{16^j v_i\}$. The first $j$ digits of all the **inputs** are still uniform independent. Reveal them from least to most significant. The vertex digits in each position are sums of the current input digits with fixed carries from lower positions. The preceding bound gives at most $p_d^j$ for alternating equality at all $j$ positions, uniformly in the remainders.

The real representative $(99+x_S)/Q$ differs around the circle from $v_S$ by a signed quantity in $[-(d+1)/q,99/q]$. Indeed $v_S$ equals $(x_S+\epsilon)/q$ modulo one with $0\le\epsilon<d+1$, and $(99+x_S)/Q-x_S/q\in[0,99/q]$. If the first mismatch occurs at depth $j$, some vertex is within these one-sided distances of a depth-$j$ boundary. This event is contained in a union of short intervals for $\{16^j v_S\}$. That remainder is uniform on a grid of at least $q$ points. Counting both ends costs at most $((100+d)16^j+2)/q$ per vertex. The containing event depends only on the input remainders at depth $j$ and therefore also only on the remainders at depth $j-1$. On an actual equality the first $j-1$ ideal digits must pass. Use their conditional bound before summing the boundary probability. Thus
$$
 \mathbb E_a M_d(h_a)\le
 B_d=p_d^4+\sum_{j=1}^4 p_d^{j-1}2^d
           \frac{(100+d)16^j+2}{q}.
$$
This argument needs neither independence of digit positions in a field word nor an exact period of $2^{32}$.

## Averaging the multipliers

For a target of $N$ words, multiplicativity over the coordinates and translation invariance give $M_d(f)=\prod_j M_d(h_{a_j})$. For the fixed output character, the coefficient octets $a_j$ on the original tape are independent uniform **within each logical side** by the [packing calculation](../affine/argument.md#one-exceptional-event-for-all-these-spaces). This holds for a character active on only one small component. No joint independence between sides is used.

On the original tape let $A,B$ be the two side products of $M_d(h_{a_j})$. The pointwise upper bound on the fiber bias only reads the exposed target multipliers. Drop the indicator for choosing this test after applying that bound. Cauchy–Schwarz gives $\mathbb E\sqrt{AB}\le B_d^{N/2}$. Jensen now bounds the mean absolute bias by $B_d^{N/2^d}$. Even if all selected positions happen to be on the same side, the same inequality holds. [The integer checks](cubes.log) raise the bounds to integer powers. [The accounting](README.md#charging-the-comparisons) uses the means one Fourier coefficient at a time.
