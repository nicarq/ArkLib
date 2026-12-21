# A bound for the original response

For the unchanged schedule, the pointwise bound is $D\le12.371612136$. The eight existing split comparisons give $\mathbb E[1_{R_2}D]\le12.362585656$ for every fixed admitted request under the ideal sampling hypotheses of [halfrows/README.md](../halfrows/README.md). These inequalities concern the original charge, which can exceed one. Neither establishes the L3 diagnostic. Both bounds use the physical image energies in $x_D$ and $V$. The abstract [pooledcost/Statement.lean](../pooledcost/Statement.lean) definition of `Ceiling` allows arbitrary $x_D$ and needs the old floor bound instead.

## A lower bound on both column prices

Use the cell prices $p_i$, multiplicity $m_i$, and four bands of [collective/README.md](../collective/README.md). For $1\le t\le14336$ define
$$
 \psi_i(t) = t\min_{n\in\{1,m_i\},\ t\le T\le14336n}
   \frac{n[p_i(\lfloor T/n\rfloor)-p_i(0)]}{T},
 \qquad \psi_i(0)=0.
$$
Use integer $T$. Each unsplit cell contributes one energy $t$, and a split cell contributes its two undoubled half energies as separate terms. Call these energies the pieces of the column. They sum to the physical column energy due to the images by the packing identity. Within any one cell, choose $n=1$ and $T$ its energy. Summing $\psi_i(t)$ over its pieces gives at most $p_i(T)-p_i(0)$. For the entire column choose $n=m_i$ and $T$ the sum of all its pieces. This gives at most $m_i[p_i(\lfloor T/m_i\rfloor)-p_i(0)]$. Zero totals hold directly. Taking the smaller bound and summing columns proves
$$
 \sum_{\rm pieces}\psi_i(t)\le V-F,\qquad F=7726610880 .
$$
This uses the actual floor in the second price. No convexity of the rounded tables is required.

## The numerator of the multiplier

Write $a_i,b_i,c_i$ for the rounded means of the whole, doubled half, and residual prices. Write $\pi_i$ for the residual quartic of [collective/mixture.py](../collective/mixture.py). Set $B_i=\max(0,\pi_i(0)-c_i)$. For each of the two ratios below, the integer replay checks
$$
 p_i(t)-a_i\le r\psi_i(t),\qquad
 \pi_i(t)-c_i\le B_i+r\psi_i(t).
$$
The split piece has price $(p_i(2t)-b_i)/2$. Bound it by $r\psi_i(t)+H_i(t)$ with
$$
 H_i(t)=\left(\frac{p_i(2t)-b_i+1}{2}-r\psi_i(t)\right)_+,
 \qquad 0\le t\le7168.
$$
The extra unit also covers the split rounding allowance. Every right side is nonnegative. This covers the price and the choice of zero on structural or accidental zeros, including a zero half, a zero group or a single zero plane inside an active image. In particular the residual at zero need not be negative.

In each block, sum the largest $B_i$ values over as many rows as there are residual positions, then multiply by eight for the planes. The row counts come from [halfrows/README.md](../halfrows/README.md). The physical band at slot $k$ is that of column $(3312+k)\bmod512$. All eight planes in each row have the same band. This upper bound permits every legal designation and gives $B=3142984234352237324/48828125$. Write $H$ for the sum of $H_i(t)$ over the 128 split pieces. On every assignment, the original no-merge quantity of [signed/credit.md](../signed/credit.md) satisfies
$$
 x_D\le\frac{\alpha}{g}\big[B+r(V-F)+H\big].
$$

## Using the credit before the multiplier

Take $S,\alpha,\beta_0,\gamma,g$ from [residualrank/response.md](../residualrank/response.md) and put $d=\alpha+\beta_0$. The raw proposal satisfies $P\le(S-\alpha V)_+$, including stops and the disabled case. Therefore $D\le(\gamma/g)m(x_D)(S-dV)_+$, where $m$ is the original multiplier with branches $0,5,1/(1-x_D)$. Define
$$
 v_*= F+\frac{4g/(5\alpha)-B}{r},\quad
 \delta=v_*-H/r-V,\quad L=S-dv_*+dH/r.
$$
The replay checks $F<v_*<S/d$ and $dg\le 5\alpha r(S-dv_*)$. If $\delta\le0$, the multiplier is at most five and $(S-dV)_+\le L$. Otherwise $x_D\le 4/5-\alpha r\delta/g$, so
$$
 m(x_D)(S-dV)_+\le\frac{L+d\delta}{1/5+\alpha r\delta/g}\le5L .
$$
Thus $D\le5\gamma L/g$ everywhere. The denominator comparison does not assume $x_D=\alpha(V-M)/g$.

* The first ratio $r=23868458183443/24441180160$ gives $H=0$ everywhere. The bound rounds up to 12,371,612,136 billionths.
* The second ratio $r=2808871581174123365179/11092971200000000000$ leaves a split excess. On the independent digit grid its mean per half-plane is at most 10 units. The replay convolves 16 weights one and 48 weights two and rounds $H_i(t)$ upward before summation. On a zero source, $H_i(0)=0$.

On the good event of [halfrows/halves.md](../halfrows/halves.md) use the established uniform marginal comparison separately for each split half, dropping unrelated restrictions first because the excess is nonnegative. The selected density is at most $(251/250)(2^{32}/(2^{32}-99))^{1280}<201/200$. No independence between images, planes, halves or blocks is needed under the reached law. The expected good-event excess is at most $128\cdot10\cdot201/200$. For the reached L2 comparison use the [split-row union](../halfrows/halves.md) and the [local moving ranks](../exterior/argument.md) directly. With $q=4294967197$ the required exception allowance satisfies
$$
 1.003291\left(88\cdot 2^{-98}+264\cdot2^{-129}+8\cdot2^{-130}
       +4\cdot20q^{64}(33^2/q)^{1024}\right)<2^{-91}<2^{-76}.
$$
The final four rank terms already cover the moving blocks in [the activation step](activation.md). The earlier selection factor compares the selected L0 and L1 values with a single draw at each level. All uses of a half-image law require the original designation based on the root, made before observing prices. The constant term is positive and reached mass is at most one. Thus the expectation rounds up to 12,362,585,656 billionths.

Run `python3 -B certificate.py /path/to/prices.json`. The checker verifies the tariff digest used in [pooledcost/replay.py](../pooledcost/replay.py), both digit distributions, the three means per band, the inventory, and the integer inequalities. The local comparison and the identification of the original physical assignments remain written steps.
