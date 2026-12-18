# Separating the common point and the mixed terms

Use the [raw experiment and weights](signed.md#one-common-draw) throughout. A column with $j<240$ uses digit plane $j\bmod8$ of opening block $\lfloor j/8\rfloor$. All opening blocks depend on **the same** extension-field point. Only the masks are independent of that point.

## Comparing projections

Use the [projection matrix and character argument](../excess/argument.md#the-shared-point). For a logical coefficient $i$ of block $b$ the matrix column consists of the $i$-th coefficients of $e_k(s_{b,h}-s_{b,0})$, $1\le h\le1023$, $0\le k<4$, with $e_0=1$, $e_k=X^{16k}+X^{-16k}$ otherwise. The same proof works for columns taken from different blocks. A linear combination on their direct sum that has a nonzero entry in some row gives a nonconstant multilinear form at the shared point. A nontrivial character therefore has bias at most $9/q^4$ whenever the selected columns are independent over $\mathbb F_q$, $q=2^{32}-99$. For one block the prior choice of $P$ already supplies this property.

For cross-block checks restrict to the 256 rows $h=137n\bmod1024$ for $1\le n\le64$, all four $k$. Entries are integers of absolute value at most 64. A nonzero minor of order up to four there has absolute value at most $(2\cdot64)^4<q$ by Hadamard. Nonvanishing over the rationals or modulo three therefore suffices. The restriction can miss valid projections.

## Linear weights

[For the signed calculation](charges.py) group the nonzero restricted columns by primitive integer direction up to sign. Distinct classes give independent directions over the base field in the preceding character comparison. Let $p$ be the largest multiplicity. An alternative bound of 30 uses the 30 blocks directly and Cauchy between blocks. Use that bound if any restricted column is zero or the multiplicity exceeds 30.

One projected scalar contributes the centered balanced digit square $f=d^2-43/2$, with $|f|\le85/2$. On the full $2^{32}$ grid it has variance $1513/4$. Different planes of the same word are independent on this grid. Omitting 99 words and applying the [Fourier bound of 1200](../excess/argument.md#the-digit-spectrum) changes a same-word product moment by at most
$$
 99(85/2)^2/q+9\cdot1200^2/q^4<1/20000.
$$
For the diagonal use this as an upper error since the product is nonnegative. For different planes the grid expectation was zero. Between distinct directions use $(99(85/2)/q)^2+9\cdot1200^2/q^4<10^{-10}$ for the absolute product expectation.

For coefficients $\beta_0,\ldots,\beta_7$ on one word the second moment is at most $379\sum\beta_i^2$, charging the errors by $(\sum|\beta_i|)^2\le8\sum\beta_i^2$. Cauchy within each direction class costs $p$. Each block has logical squared weight sum at most 416 and absolute weight sum at most 224. For $L^2=\overline{s^2}$ we obtain
$$
 \mathbb E(\overline{sD})^2 \le
 \left(379\cdot416p/512 +10^{-10}\cdot240\cdot224^2/512\right)L^2
 \le(157665p/512+.0001)L^2 .
$$
The alternative 30-block estimate uses the within-block character comparison for distinct words, with the off-diagonal cost absorbed in $157665$. Also $|\mathbb E\overline{sD}|\le.001L$ from the [prior marginal mean bound](../score/digits.md#the-sign-of-the-opening-correction).

## Squared responses

Use $t,d,y$ as in [the price calculation](reduction.md#moment-inputs). Each term in a product with at most two $d$ factors from each of two blocks involves at most two words per block. It suffices to certify that these at most four words have independent directions, or handle an exact duplicate separately.

[The finite check](projected.py) encodes each restricted column modulo three with two bitsets marking its ones and twos. In each block it collects the projective classes of single columns and of the sum and difference of every two distinct projected columns. A zero result fails the test. These are all nontrivial combinations of at most two coefficients up to scale. Two blocks with disjoint sets cannot have a nonzero relation supported on at most two words of each. An intersection is accepted here only when the entire input blocks and projection masks are identical. In that case the same evaluation is used twice. The [repeated case](projected.log) has three such block pairs.

The product comparison is termwise. It replaces the projected words in distinct certified blocks by independent uniform field words, and common blocks by the same vector of uniform field words. It asserts no total variation estimate for the full output. For each degree one through four the scaled monomial error is at most
$$
 \epsilon=(9/q^4)(224\cdot1200/1000)^4 <10^{-26}.
$$
The factors from $t$ are independent of the point. In expanding $(t_j+d_j)^2(t_l+d_l)^2$ the total error is at most $100\epsilon$ by Cauchy and $\mathbb E t^4\le1.21$.

For one column with grid variance $s$ the field words have a common one-word mean for the same digit plane, so cross terms between different words in the second moment are nonnegative. The mean magnitude of $d$ is at most $\mu=224\cdot99(85/2)/(1000q)+\epsilon<10^{-6}$. Deleting words from an individual second moment loses at most $99(85/2)^2/q$. Therefore
$$
 \mathbb E y^2\ge \mathbb E t^2+s-
 (2\mu+416\cdot99(85/2)^2/(10^6q)+\epsilon)
 \ge \mathbb E t^2+s-.000003 .
$$
The full-grid second and fourth moments for $d$ are at most $s\le.157352$ and $3s^2$ by the [grid calculation](../powers/argument.md#the-shared-partial-opening-point). The field upper bounds use density $(2^{32}/q)^{128}$ and add $\epsilon$. They are below $.158$ and $.075$.

For two projected columns the uniform field comparison of the **nonnegative product of squares** is bounded by its full-grid expectation times $(2^{32}/q)^{256}<1.000006$. For distinct planes of one block or distinct certified blocks the two grid deviations are independent and centered. Thus the full-grid joint expectation is
$$
 \mathbb E(t_j^2+s_j)(t_l^2+s_l)\le17 .
$$
The increase over this value is at most $.000006\cdot17+100\epsilon$. In the covariance subtraction the two marginal lower estimates cost at most another $.000006$, since each of the relevant second moments is below one. Hence the covariance increases by at most $.000120$ compared to $\operatorname{Cov}(t_j^2,t_l^2)$.

Identical planes on repeated blocks share one variable. Expanding the product gives additional grid terms bounded in absolute value by
$$
 4(.71)(.158)+4(.85)(.11)+.075 .
$$
Here $\|t\|_2\le.85$, $\mathbb E t^2\le.71$, and the absolute third moment of the grid deviation is at most $.11$ by Cauchy. Including the same density and error bounds gives an increase below one. With exactly one opening the increase is $2\mathbb E d_j\operatorname{Cov}(t_j,t_l^2)$ in signed form, of magnitude at most $.000020$. With neither it is zero.

Multiply these costs by $c_j c_l/N^2$, using the largest possible coefficient at each column, and sum over both orders of distinct columns. Require at most 10 ppm. [The six totals](projected.log) are all smaller.

## Mixed mask terms

It remains to compare the squares $t_j^2=U_j+V_j$ defined in [the remaining criterion](README.md#remaining-probability-question). No point or high term occurs here. The following argument covers **every** ordered pair of columns simultaneously, even when the respective roles reuse a physical cell. Use unscaled $X,A$ until the final division.

For the low pair at $j$ let $B_j$ be the weighted variance sum $\sum_i w_i^2 \nu(p_i)$ on the independent grids of the actual parities. Here $\nu(0)=420,\nu(1)=336$. Thus $B_j\le350000$ and it can depend on the supports. In the expansion of $X_j^2$ the constant contribution conditional on those parities is exactly $B_j$. All remaining terms have a nonzero low label on one or two distinct positions. Require [squared distances](../harmonics/argument.md#mixed-moments-with-the-low-pair) $D_1\ge30000^2$ and $D_2\ge28000^2$ and leading squared norm at most $6000^2$ at every physical pair. Consequently
$$
 |\mathbb E X_j^2-\mathbb E B_j|\le1,\quad
 |\mathbb E X_j A_l|\le1,\quad
 |\mathbb E (X_j^2-B_j) A_l^2|\le1,\quad
 |\mathbb E X_j A_j A_l^2|\le100 .
$$
Indeed for the four cases the norm gaps are at least 28000, 24000, 16000 and 12000. Multiply the corresponding $e^{-\mathrm{gap}^2/4096000}$ by $L^2,LF,L^2F^2,LF^3$ respectively, $L=42\cdot448$, $F=27\cdot448$. The [exact checks](mixed.py) lower bound $e$ by $2.71$. This argument keeps support-dependent parity phases inside the bound by using the deterministic coefficient envelopes before averaging over supports.

In $A_l^2$ write $a_0=416\beta^2$ for the constant from exact cancellations. Require $683 L_1\le100$ using the [ordered noncancelling character sum](../harmonics/argument.md#four-first-harmonics). The noncancelling real expectations are nonnegative conditional on the supports. Thus $\mathbb E A_l^2\in[a_0,285000]$ and
$$
 \mathbb E B_j A_l^2\le a_0\mathbb E B_j+350000\cdot100 .
$$
This last step uses the deterministic cap on $B_j$ and permits full dependence. The preceding estimates yield
$$
 \operatorname{Cov}(X_j^2,A_l^2)\le35285001,\qquad
 |\operatorname{Cov}(X_j A_j,A_l^2)|\le285100 .
$$
Dividing by $10^{12}$ gives an upper bound of $.000072$ for $\operatorname{Cov}(U_j,V_l)+\operatorname{Cov}(V_j,U_l)$. Bound the weighted sum by the sharper constant $2(35285001+2\cdot285100)/10^{12}$ times the square of the average of maximal $c_j$. Require at most 4 ppm. [The totals](mixed.log) are below 3.046 ppm. The two sums involving only $U$ or only $V$ are still open.
