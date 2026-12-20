# Fourier norm for a character supported on one small factor

On the unchanged unsplit polynomial f of `general/README.md` with the parameters of `residualrank/response.md`, the normalized Fourier mass on **all nonconstant frequencies active on just one small component** is below 48. This holds for each band and each of the 160 residual placements. A uniform absolute bias of $2^{-40}$ on this class alone therefore costs below $2^{-31}$ after allowing all ten physical rows, the $251/250$ early selection multiplier and weights adding to at most one.

## Pair the frequencies

Under the coefficient dot product, a frequency supported on one component of $F[X]/(X^{128}+1)$ has
$$
          \xi_{i+64}=\sigma\xi_i,\quad 0\le i<64,\qquad \sigma^2=-1.
$$
This is the same pairing used in `frequency/argument.md`. Fix one choice of $\sigma$. In a product $\prod_{i=0}^{127}g_i(x_i)$ the sum of absolute Fourier coefficients on the resulting subspace factors over these 64 pairs. On a pair it costs at most
$$
 \sum_t|\widehat g_i(t)\widehat g_{i+64}(\sigma t)|
 \le \|g_i\|_2\|g_{i+64}\|_2
$$
by Cauchy–Schwarz and Parseval with normalized counting measure. If one function is constant one, the other costs just the absolute value of its mean. These bounds even include the zero frequency.

Let $X_\ell$ be the centered plane energy, normalized by 400. The 32 unit weights and 96 double weights sum to 224. Hence
$$
 X_\ell=\frac1{400}\sum_i w_i (d_\ell(x_i)^2-43/2),
 \qquad w_i\in\{1,2\}.
$$
For a fixed product of r plane energies, expand by selecting one scalar i from each factor. At a word receiving j selections let $g_i$ be the product of their centered digit squares. The plane indices can repeat. Write
$$
 M_j=\frac{2^{32}}{16q}\sum_{a=-8}^7 |a^2-43/2|^j,\qquad
 B_j=\sqrt{M_{2j}}.
$$
Then $|\mathbb E g_i|\le M_j$ and $\|g_i\|_2\le B_j$ for $j>0$. Indeed, the actual q words omit only 99 of the full digit strings. Enlarge the nonnegative absolute moments to that grid and use Hölder on the j individual factors. With one selection the signed mean on the full grid is zero, so use $99(85/2)/q$ instead for its absolute mean.

## Count all selections together

For a pair of double weights and r selections among that pair, use the following bounds including the weights but before dividing by $400^r$:
$$
 T_0=1,\quad T_1=4\cdot99(85/2)/q,\qquad
 T_r=2^r\left(2M_r+\sum_{i=1}^{r-1}{r\choose i} B_i B_{r-i}\right)
 \quad(2\le r\le12).
$$
The first term handles all selections on a single side. The others split labeled selections across both sides. With two unit weights divide by $2^r$. With mixed weights, use the average of the double-double and unit-unit bounds. Indeed the split coefficients are symmetric in the two counts and $2^i+2^{r-i}\le 2^r+1$.

Use exponential generating polynomials with coefficient $T_r/(400^r r!)$ for the two double weights, and likewise for the other pair types. Call the double-double and unit-unit versions A and B. Replacing one of each by two mixed bounds only increases the product coefficientwise since
$$
 ((A+B)/2)^2-AB=(A-B)^2/4
$$
and A dominates B coefficientwise. We can therefore use 32 double-double and 32 mixed factors, irrespective of which weights are paired. Let $D_r$ be $r!$ times the coefficient of $z^r$ of $A^{32}((A+B)/2)^{32}$. This bounds the restricted Fourier mass of any r-fold product of the centered plane energies. Binomial convolution in `factor.py` computes the $D_r$ through degree twelve. It rounds the square roots upwards.

## Apply the charge polynomial

Use a,b,k from `general/allowance.py` and $p,c,h$ from `residualrank/response.py`. For each band let w be the least allowed residual weight and set $\lambda=8h/(1000w)$. For a polynomial T let $T_*$ denote coefficientwise absolute values. With $V=\lambda a_*$ and $U=\lambda b_*$ form
$$
 M(z)=p+c(V+4V^2/3)+\tfrac95\,\mathrm{SQUARE}_*(U)
       +7\lambda k\,\mathrm{ERROR}_*(z).
$$
The factor eight pays for the choice of plane at each occurrence of a, b or the error polynomial. The restricted Fourier mass of f is at most $\sum_{r=0}^{12}D_r[z^r]M(z)$ by expansion and the triangle inequality. In this nonnegative bound the least weight covers all larger ones.

Run `python3 factor.py`. Per sign the four bounds, rounded up to six decimals, are 12.732788, 10.793292, 22.410250 and 23.053264. Each is below 24. Add the two sign options. For the independent coefficient check run `python3 -B /path/to/factor_verify.py` from `columnlaw/sparse` in the source research tree. It uses the existing formulas to verify all entries and the least weights. Logs are in `factor.log` and `factor_verify.log`.
