# The raw low response digit at a covered column

Use [the same local groups](columns.md#separating-a-column-without-conditioning-on-its-other-entries). A column is **covered** if at least one designated cell in it comes from a nonzero source block. The source is the S2 block used to compute that image. It may happen that the realized cell is zero even though the source is active. Let $c$ be the number of covered columns. All statements include reaching L3, and average over earlier setup and coins for any fixed honest request. They impose no lower bound on $c$.

Before testing a raw L3 candidate, consider the low balanced residue modulo 32 of any one response scalar in a covered column. Use the integer response, including when its high digit would overflow. An unfiltered mask has the first $2^{98}$ colex supports and 31 independent uniform signs by the [stream specification](../refs/stream.rs#L10). These masks are fresh at L3. Fix the history and the other eleven masks. Their entire effect on this scalar is a translation. Negacyclic signs have no effect on the next formula.

## Bounding squared bias before averaging over histories

Take an active designated cell with packed coefficients $y$. Write $\ell$ for a nonzero frequency modulo 32, $f(z)=\cos(2\pi\ell z/32)$ and $B$ for the random support. Up to a fixed rotation or reversal of $y$, the magnitude of the characteristic function at that frequency is
$$
 |\gamma_\ell(y)|=\left|\mathbb E_B \prod_{k\in B}f(y_k)\right|.
$$
On the group's own good fibers pass to independent uniform logical digits on $[-8,7]$, at the [one-group density cost](columns.md#charging-the-designated-cells-under-the-reached-law). Make this comparison for the **nonnegative squared magnitude**, after removing the arbitrary translation. Other masks can use data depending on this cell.

On the independent grid, square by taking two independent supports, expand, factor over logical groups, and take the absolute value of each group expectation. After this step the sum has nonnegative summands. Enlarge to all ordered weight-31 support pairs, retaining the original denominator $2^{196}$. Permutations of the packed coordinates now have no effect. Use $t,u$ to mark the two support sizes. For a group with physical values $y_i$, the coefficient majorant sums the absolute expectations for each choice of the two subsets in $\prod_i (1+t f(y_i))(1+u f(y_i))$.

For a logical digit $x$, let $D_\ell=|\mathbb E e^{2\pi i\ell x/32}|$. This is zero at every nonzero even frequency, and $1/(16|\sin(\pi\ell/32)|)$ at odd frequencies. Thus $D_\ell\le a$ with $a=0.64$ at $\ell=\pm1$, $0.22$ at the other odd frequencies and zero at even frequencies. [The check](digits.py) uses $\pi>3.14$ and $\sin z\ge z-z^3/6$ at the two lower endpoints.

For $\ell\ne16$, the following coefficient bounds suffice for the 32 singleton groups and 48 pairs $x+y,x-y$ from the [signed packing](../law/prefix.hpp#L35).
$$
 \begin{aligned}
 U&=1+a(t+u)+tu/2,\\
 V&=1+2a^2(t+u)+tu+2a\cdot0.64(t^2u+tu^2)+d\,t^2u^2,
 \end{aligned}
$$
where $d=1/4$ at odd and $1/2$ at even frequencies. To check the pair terms let $g=f(x+y)$ and $h=f(x-y)$. The first moments have magnitude at most $a^2$, and $\mathbb E g^2=\mathbb E h^2=1/2$. The product $gh$ averages to zero by the double-frequency identity. In $g^2 h$ or $gh^2$, cosine multiplication bounds the absolute expectation by $(a^2+aD_{3\ell})/2\le0.64a$. The last term $\mathbb E g^2 h^2$ is $1/4$ plus one eighth of the sum of the two fourth-frequency cosines in expectation. At $\ell=16$ a sign is purely parity and both entries in a pair have the same fair parity. Then $U=1+tu$ and $V=1+t^2+u^2+4tu+t^2u^2$.

In all cases $b_\ell=2^{-196}[t^{31}u^{31}]U^{32}V^{48}$ bounds the reference mean squared magnitude. [Integer extraction](digits.py) uses denominator 10,000 per group. The largest $b_\ell$ is at $\pm1$. [Direct numerical checks](checks.py) of all group terms at the 31 frequencies are diagnostics only.

## Consequences and limitation

By Parseval and Cauchy–Schwarz, squared total variation from the uniform residue is at most $\sum_{\ell\ne0}|\gamma_\ell|^2/4$. The same upper bound works when averaging the remaining masks. Markov, a union over at most $1008\cdot128$ cell-rotation choices, and the common rank and selection charges give the reached mass of any covered scalar exceeding distance $\delta$ at most
$$
 2^{-91}+\frac{1.009\rho\cdot1008\cdot128}{4\delta^2}\sum_{\ell\ne0} b_\ell.
$$
At $\delta=0.01$ this is less than $2.628\cdot10^{-9}$.

There is a separate direct estimate of the conditional **mean** weighted low energy $U_c$ on these columns, before selection. For the square of a balanced residue, the cyclic second difference is $2-64{\bf1}_{16}$. Its mean is 85.5 and its nonzero normalized Fourier coefficients are $(-1)^\ell/(2\sin^2(\pi\ell/32))$. Their absolute sum is $256-85.5=170.5$ by evaluating at 16. Choose one active designated cell per covered column before drawing the masks, possibly from the whole history.

The positive excess of $\mathbb E[U_c\mid h]$ over $19152c=224\cdot85.5c$ is at most a sum of the absolute biases weighted by the packing weights and the absolute Fourier coefficients. Cauchy–Schwarz gives the square at most the sum of weights, bounded by $512\cdot224\cdot170.5$, times the corresponding weighted sum of squared magnitudes. Enlarge this latter sum to all designated active cells before the local comparisons. Consequently the reached mass of a mean excess over $s$ is at most
$$
 2^{-91}+1.009\rho\cdot512\cdot1008\,(224\cdot170.5)^2\max_\ell b_\ell/s^2.
$$
At $s=1024$ this is below $2.920\cdot10^{-9}$. [Other tolerances](digits.log) use the same calculation. The realized low energy can still fluctuate around this mean. The estimates cannot be multiplied across coordinates, transferred to a conditional law given passage, or used alone as a tail bound for all of L4.
