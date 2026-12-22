# Passing the column bound through retries

Use the notation of [the separate prices](../separate/prices.md) and write $\alpha=.832$, $\eta=.008$, $\sigma=.839$. On structural zeros of [the designated sources](grid.md) count each designated plane as 4,816. Use these enlarged energies in the sums $s_j$ and price $A^*$, leaving every other image and response unchanged. Count the [grid exceptions](grid.md#one-exceptional-event-per-column-tilt-and-angle) once at $2305\cdot10^{-9}$ and keep the old $10^{-9}$ allowance from (1) in the separate prices. There is no new test on the prover.

## The large energies

At a passing point let $E_j^*$ be the column energy with the enlarged image contributions and the same binary cap. Use the actual opening when present. In the calculation of q use
$$
 y_j=\begin{cases}
 \alpha C_k/10^9+\eta,&E_j^*\le122500,\\
 C_k/10^9,&E_j^*>122500 ,
 \end{cases}
 \qquad k=\min(2850,\lceil E_j^*/50\rceil).
$$
The [support](support.md) and [grid](grid.md) comparisons justify the first case. Monotonicity of the original prices justifies the second. These estimates hold on the same inputs for all rotations, masks and points of the later stages. In particular they apply uniformly over the candidate index absorbed by the binary cap. Take $q=\min(1,\sum_j y_j/512)$ on a pass and zero on a failure.

Keep $\delta=1/65536$, $r=.997296$ and the definitions of $p_m,W,p$ from [the earlier comparison](../separate/prices.md). They now use this q. In particular we still have the moment inequality $\mathbb E(Wq\mid m)\ge r\mathbb E(W\mid m)$ for every L2 mask tuple m. The response energies and $\mu$ themselves have not changed.

For any of the nine triples of intercepts $d_i$ and coefficients $(\lambda,a)$ in [the price comparison](../separate/prices.md#comparison-for-a-single-price), the following holds in classes 0–3:
$$
 y_j\le \eta+\alpha\left(
 d_i +\frac{a}{m_i}\sum_v b_i(e^*_{jv})+\lambda c_i R_j^6/10^{26}\right).
 \tag{1}
$$
At small energies use the earlier pointwise inequality on this list of image energies. At a larger knot the [direct check](discount.py) uses
$$
 R_j\ge50k-49-19864-4816\,1_{\{i<2\}}-224\,1_{\{i=1,2\}}-14336m_i.
$$
With $\lambda\ge1/4$, just the last term times $\alpha$ covers the entire original price at every such knot including the last one. All other terms on the right are nonnegative.

## The two point blocks

In class 4 let $x_j$ be the upward multiple of 50 of
$$
 (s_j-4\cdot4816+L_j+M_j+H_j-19264)_+ .
$$
As in the [point argument](../balanced/opening.md#obtaining-the-point-prices), consider fixed m with $p_m\ge\delta$. Each $x_j$ is fixed across the passing points. The upper energy is $38752+x_j+O_j$, with $O_j\le14336$.

If $x_j\le69400$, this upper energy is at most 122,500. Use $\eta$ plus $\alpha$ times the original convex guide, in the original units. For $x_j>69400$, use the constant 512 at this column. It is covered by $\alpha\lambda c_i R_j^6/10^{26}$ alone on passing points since
$$
 R_j\ge69401+4\cdot4816-600-4\cdot14336=30721.
$$
[The calculation](discount.log) gives more than 606 before rounding down.

If even one column is large, apply the **whole** eight-column comparison at surrogate energies with $x_j=0$ in each large column. Including the nonnegative guide on each surrogate column bounds the sum on the small columns from above. This retains the eight factors needed in the point comparison. For each large column include 512 separately and pay also for the surrogate contribution. The [quote check](discount.py) bounds the extra payment at zero by 1 before multiplying by $\alpha$. The total at most $512+\alpha$ at each such column is still covered by its sixth power. Thus the point mean of W times the sum of the eight charges satisfies (1) after summing the right sides with the same W and averaging over the point. Indeed every surrogate input is determined by m before this averaging. The surrogate vector only supplies an upper bound. No distribution of new physical points is needed.

## Scaling both charges

Sum with weights W, then use $0\le W\le1$ on the response terms. With $\bar d=\sum_i n_i d_i/512\ge0$ this gives
$$
 p(r-\eta-\alpha\bar d-\alpha a A^*)\le \alpha\lambda\mu .
$$
Multiply through by $\sigma/\alpha$. Since $\sigma(r-\eta)\ge\alpha r$ and $\sigma\le1$, this implies
$$
 p(r-\bar d-a\sigma A^*)\le\lambda\sigma\mu .
$$
All nine inequalities hold simultaneously at the same prefix. [The separation proof](../separate/split.md) therefore applies at $\sigma\mu,\sigma A^*$. By the original first-passing comparison at L2, for every fixed request,
$$
 \Pr[H_3]\le2306\cdot10^{-9}+
 \frac{200}{199}\left(\frac1{65536}+
 \int\min(1,\Phi(\sigma\mu))+\int\min(1,\Psi(\sigma A^*))\right).
$$
The estimates use the actual earlier reached mass. Nonnegative costs permit dropping the restrictions used to handle exceptions on the right. For any estimate based on the earlier rank comparisons include their exception costs as in [the original response estimate](../strips/README.md#pricing-on-the-actual-law).
