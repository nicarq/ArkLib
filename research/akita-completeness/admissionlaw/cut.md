# When correlation helps the L4 energy test

Use the [same sampling law](orbit.md#sampling-law), conditional on the inner event. The row masks are independent. Entries of a row may be dependent. For the map $V$ from masks to the unwrapped response write $G=V^\top V$, in eight by eight blocks of size 128. As in the [earlier variance estimate](../single/admission.md#filtered-challenge-variance) set
$$
 D=\sum_i\|\operatorname{offdiag}(G_{ii})\|_F^2,\quad
 B=2\sum_{i<j}\|G_{ij}\|_F^2,\quad
 d=31E-S.
$$
The letter $B$ counts both orientations. We want a lower bound on the probability of $Y\le S$ even for positive $d$.

## A sign change between two groups

A uniform balanced cut of the eight rows separates any pair with probability $4/7$. Some cut has crossing submatrix $N$ with $\|N\|_F^2\ge2B/7$. Choose it using the input only. Write $Z=2c_L^\top N c_R$ and $Y=Y_0+Z$. Negating the masks in $R$ sends $Y$ to $Y_0-Z$ without changing the law. By the triangle inequality and exact isotropy,
$$
 \mathbb E|Y-S|\ge \mathbb E|Z|,\qquad
 \mathbb E Z^2=4\lambda^2\|N\|_F^2\ge8\lambda^2 B/7.
$$
See [weightedCut](AdmissionLaw.lean#L253). This is useful when cross-row contributions are substantial.

## A fourth moment without coordinate independence

On the unfiltered shell, for $x=\langle c,v\rangle$ the fourth moment is
$$
 \lambda\sum_i v_i^4+\frac{6\cdot31\cdot30}{128\cdot127}\sum_{i<j}v_i^2v_j^2
 \le\lambda\|v\|^4.
$$
The second moment is exactly $\mu=\lambda\|v\|^2$ both before and after restriction to the inner shell. Charge $(x^2-\mu)^2$ at cost $1/\alpha$ to obtain $\mathbb E_I x^4\le K\mu^2$, with $K=1+(1/\lambda-1)/\alpha$. For a linear form across several independent masks the same constant works by fourth-power expansion, since $K\ge3$.

For any symmetric block matrix $P$ of the same type with constant diagonals on all diagonal blocks, put $D_P,B_P$ as above. Then
$$
 \operatorname{Var}(c^\top Pc)\le\lambda^2(kD_P+2B_P),\qquad
 k=\frac{2\cdot31\cdot30}{128\cdot127\alpha\lambda^2}.
$$
The constant diagonal contributes a deterministic term on a fixed-weight mask. Unfiltered sign cancellation leaves precisely the two orderings of a pair in the square of the remaining diagonal-block term. Conditioning on the inner shell then costs $1/\alpha$. Different diagonal blocks are independent. Distinct cross terms have zero covariance by the independent sign of a whole row. Each unordered pair contributes $4\lambda^2\|P_{ij}\|_F^2$ by isotropy. The [original proof](../single/admission.md#filtered-challenge-variance) also applies to any subset of rows.

Take $P=N^\top N$. Every block of $G$ is a sum of products of negacyclic multiplication matrices and their transposes. These are polynomials in the orthogonal signed shift $X$ with $X^{128}=-1$. The same holds for the blocks of $P$, so diagonal blocks have constant diagonals. On the right group, $P$ commutes with blockwise $J=X^{64}$ and $J^\top=-J$, $J^2=-1$. A unit eigenvector for the largest eigenvalue has an orthogonal unit partner given by $J$. Positivity gives $\lambda_{\max}(P)\le\operatorname{tr}(P)/2$ and $\|P\|_F^2\le\operatorname{tr}(P)^2/2$. As $k\ge2$, the variance estimate yields
$$
 \mathbb E\|Nc_R\|^4\le\lambda^2(1+k/2)\operatorname{tr}(P)^2.
$$
Apply the linear fourth moment on the left conditional on $c_R$. Thus
$$
 \mathbb E Z^4\le K(1+k/2)(\mathbb E Z^2)^2\le23(\mathbb E Z^2)^2.
$$
The [rational check](prices.log) rounds the constant upwards to 22.797085. For $\mathbb E Z^2>0$ use [finiteFourth](AdmissionLaw.lean#L240) with $a^2=23\mathbb E Z^2$. It integrates $|x|(|x|+2a)(|x|-a)^2\ge0$. This gives $\mathbb E|Z|\ge\sqrt{\mathbb E Z^2/23}$, also true when $Z=0$.

## Admission above the mean

Write $V_0=\lambda^2(kD+2B)$ and $\ell=\sqrt{8\lambda^2 B/(7\cdot23)}$. Then
$$
 2\mathbb E(S-Y)_+=\mathbb E|Y-S|-d\ge\ell-d.
$$
Cauchy–Schwarz against the pass indicator gives
$$
 \Pr_I(Y\le S)\ge\frac{(\ell-d)_+^2}{4(V_0+d^2)}.
$$
When $V_0=0$ the energy is constant. Check the mean directly. Otherwise take the maximum with the orbit, mean and applicable Cantelli estimates, then pay the [same encoding and sampler costs](orbit.md#retrying-and-integrating).

For $25033103<E\le26000000$, $4D\le B$ and $0<d\le0.015\sqrt B$, divide numerator and denominator by $B$. [prices.py](prices.py) verifies, with downward square-root rounding, an exhaustion upper bound of **0.0303%**. No estimate of the probability of landing in this region enters the calculation.

| Synthetic physical input | $E$ | Upper bound on exhaustion per billion |
|---|---:|---:|
| Spread signs, 28 enlarged cells | 25,038,566 | 11,580 |
| Aligned signs, 28 enlarged cells | 25,038,566 | 53 |
| Spread signs, 150 enlarged cells | 25,557,798 | 1,000,000,000 |
| Aligned signs, 150 enlarged cells | 25,557,798 | 13,929 |

The [controls](controls.py) change low-plane magnitudes from nine to ten in the existing [packed templates](../single/fixtures.py). [Results](controls.json) compare exact integer Gram calculations with [direct products](direct.cpp). The previous exceptional prefix's projection and main part without suffix also give only the trivial bound. Those two are partial observations. No frequency or reachability follows from a synthetic test.
