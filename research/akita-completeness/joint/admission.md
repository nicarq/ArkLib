# L3 admission for dependent rows

Use the [same model](../carry/argument.md) and [30-variable profile](../witness/input/fp32_dense.aks). Consider **any fixed** L3 physical witness S3 with coefficients bounded by 16. Zero-pad the last row. For each of its 512 ring positions put $e_j=\sum_{i=0}^{11}\|S_{3,i}[j]\|_2^2$. All twelve rows can be dependent. There is one joint nonce, with twelve independent signed challenge polynomials in one attempt, as in [equation (73)](../refs/akita.pdf#page=44) with the [pinned stream](../refs/stream.rs#L10). The same twelve challenges are reused across all 512 positions. This statement concerns the unfiltered L3 coefficient-only attempt.

The [arithmetic](admission.py) gives a sufficient condition on the histogram of the $e_j$. If each is at most 46,000, the conditional probability of exhausting the 4,096 L3 attempts is below $2^{-237}$. The following are additional sufficient conditions, with bounds rounded outward. An entry $m\times e$ means at most $e$ energy at each of $m$ specified positions.

| Energy allowances covering 512 positions | Single-attempt failure, upper bound |
|---|---:|
| $512\times43008$ | 0.479405 |
| $512\times46000$ | 0.960637 |
| $384\times43008+128\times50000$ | 0.912172 |
| $432\times43008+80\times52000$ | 0.907418 |
| $480\times38400+32\times56000$ | 0.532841 |

## A scalar comparison

Fix one output scalar. Its unwrapped integer response is a sum of 372 independently signed terms once all supports are fixed. Negacyclic wrapping changes some signs but preserves their law. The coefficient bound gives $372\cdot16<q/2$. With the [two-plane decomposition](../selection/law.py) the first excluded integers are $496,-529$. Use symmetry and separately bound the positive thresholds $T=496,529$ with $h=430,466$ respectively. For each threshold use the hinge cubic $(z-h)_+^3/(T-h)^3$.

Condition on all other terms and write $x$ for their sum minus $h$. As a function of the squared coefficient $t$, the sign average
$$
  g(t)=((x+\sqrt t)_+^3+(x-\sqrt t)_+^3)/2
$$
is convex. Its outer pieces are zero or affine and the middle piece has second derivative $3(t-x^2)/(8t^{3/2})\ge0$ where $|x|<\sqrt t$. Values and first derivatives agree at positive boundaries and the function is continuous at zero. Interpolating between 0 and 256 replaces a term of magnitude $a$ by a symmetric step of size 16 activated with probability $a^2/256$. It increases or preserves the expectation. Repeat with independent activations.

For $m$ active steps put $H(m)=\mathbb E(16S_m-h)_+^3$, where $S_m$ is the sum of $m$ independent uniform signs. It increases by convexity of the hinge. Its second difference in $m$ is an expectation of a fourth centered finite difference of the hinge with step 16, divided by four. Indeed the one-step averaging operator minus identity is half a centered second difference. The fourth difference is nonnegative since the third derivative is the increasing step function $6\mathbf1_{x>h}$ almost everywhere. Integrate that derivative over three step intervals and take one more difference.

## Averaging supports and activations

A [colex cylinder](../selection/law.py) in one row chooses $k$ positions uniformly out of the first $n$ and also includes $31-k$ prescribed positions. All signs remain unbiased. The cylinder has mass $\binom nk/2^{98}$. For now condition on a cylinder in each row.

First average any two activation probabilities among **optional positions in the same row**. The cases when exactly one is selected have the same weight and together depend only on the sum of the probabilities. When both are selected, conditional on the other active count $m$, the product of the two probabilities has coefficient $\Delta^2 H(m)\ge0$. The [pair identity](Joint.lean) gives a nonnegative gain. At a maximizer of least squared norm on the compact set of given sums, the optional probabilities must all be equal. Their selected count now has a binomial law independent of the actual support. The prescribed positions were left alone throughout this step. We now have 372 independent Bernoulli activations, including the prescribed positions. Apply the same pair identity to all of them at fixed total mean.

If $A$ and $B$ sum the activation probabilities on prescribed and optional positions of one row, then
$$
126(A+kB/n)\le31(A+B)+95(31-k)+(126k-31n)_+.
$$
Use $A\le31-k$ and $B\le n$. The remaining unused entries only increase the available energy. Consequently an upper probability for the common Bernoulli parameter is
$$
p=\min\left(1,\frac{31e_j/256+\sum_{i=1}^{12}\delta_i}{126\cdot372}\right),
\quad \delta_i=95(31-k_i)+(126k_i-31n_i)_+ .
$$
Round $p$ up on a grid of 4096. Increasing the parameter is allowed by monotonicity of $H$.

## Integrating and selecting

Compute $\mathbb EH(\mathrm{Bin}(372,p))/(T-h)^3$ for both thresholds. The [script](admission.py) uses integer sums and rounds up to a multiple of $2^{-100}$. Convolve the 12 cylinder laws for the sum of their corrections. Charge the discarded mass above 2100 in full once per scalar. Call the resulting two-sided scalar bound $r(e)$. For any histogram use
$$
  \Pr[\text{one candidate fails}]\le\min(1,128\sum_j r(e_j)).
$$
The raw bound for a position must be added **before** clipping the whole sum. No output independence is required. In [the saved table](admission.json) the first set of rows uses one uniform energy threshold and the last rows use mixed allowances.

At failure probability at most 0.960637, the independent retry bound is $0.960637^{4096}<2^{-237}$. For any nonnegative event or function of the chosen tuple, including successful selection in the event, its expectation is at most $\sum_{i=0}^{4095}0.960637^i<26$ times its one-draw upper estimate. This follows by summing over the first passing index at fixed history and dropping the last acceptance indicator. The bound does not assert that successful draws have the original distribution. The [joint transition](argument.md) also gives a version using 4,096 in place of 26 when no such histogram is available.
