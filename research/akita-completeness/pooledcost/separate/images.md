# An optional comparison for the image fee

The unconditional result in [the statement](README.md) uses the actual $Y=\sum_h w_h\min(1,\Psi(A_h))$. No reference distribution appears in its proof. Here is one **additional hypothesis** sufficient to price Y. We have not proved it on all requests with the stated deficits.

On the retained probability space, padding stops by zeros, let the statistic for one image u in class i be
$$
 Z_u=\tfrac18\sum_{t=0}^7 b_i(e_{ut}),
$$
where $e_{ut}$ is its plane t energy. For its reference law take 8 independent energies, each from 128 independent uniform digits in $[-8,7]$. Each energy is the sum of 32 squared digits and 96 doubled squared digits. Apply the same statistic to these energies. Enlarge the reference upper tail probabilities by $201/200$, capped at one. In this section the retained space includes **all** reached prefixes, with the earlier selection included in their masses.

**Hypothesis.** For each of the 300 physical images, every upper integral of its statistic is bounded by the corresponding upper integral of the enlarged reference. Here the upper integral of mass p is the integral of the first p units of the decreasing rearrangement, with fractional atoms allowed. For example, domination of all positive hinges at every threshold suffices by taking the infimum over thresholds. A marginal bound for each plane on its own would require a different argument.

One image carries weight $8/(512m_i)$ in A and there are $n_i m_i/8$ such images in its class. For any event, upper-bound the sum of its integrals by the sum of the individual upper integrals. Thus A is dominated in upper integrals by the sum of the decreasing reference statistics with factors $n_i/512$. This is valid even with complete dependence between images. Apply the increasing convex $\Psi$ to this last list to bound Y, dropping the clip for this comparison.

## Arithmetic

[eight.py](eight.py) constructs the energy masses by integer convolution, verifying total count $2^{512}$ and maximum 14,336. Move every energy at least 7,600 to the maximum. When any of the eight prices reaches the largest price, charge the maximum for the entire image with mass bounded by eight times the one-plane probability. This includes earlier ties at the maximum. On the rest round up each one-plane price-atom mass in units of $10^{-24}$ and convolve eight copies, keeping the subprobability weights without normalization.

The eighth power of the price polynomial uses decimal substitution at base $10^{200}$. The sum of the integer masses to the eighth power is strictly smaller than the base, so every coefficient fits with no carries. The precision spans the entire output. The program traps rounding and inexact operations and checks the total mass and first moment of the unpacked product by identities at one.

Compute the upper cumulative sums after density enlargement, cap at one and round each cut up in units of $2^{-63}$. This only increases the upper tail. The price sums at these cuts are in integer units of $1/8000$. [separation.py](separation.py) takes all cut points from the four response lists and adds a dyadic grid. On each resulting interval use the largest image quantile from each list immediately to the right of the left endpoint. These choices only enlarge the average. The resulting [rational sum](separation.log) gives $10^9Y\le1526961$ under the hypothesis. No assumption links the order of an image list to the order of [the response profiles](response.md).
