# Paying the full carried middle in the original response cost

Fix an admitted table and ordinary query before the honest shared ideal setup. Use the 73,231-byte plan, raw masks, original carries, pass checks, attempts and first-success law of [residualrank/response.md](../residualrank/response.md). This estimate keeps the original $D$, including its credit, positive part and image multiplier. It gives a complete response comparison **under the source and opening conditions below**. There is no first-harmonic residual.

## Bounds

The entries are integer ceilings in parts per billion. $R_2$ is arrival at the L2 search. $H_3$ is reaching and exhausting the L3 search. The direct bound already includes the response. Do not add the response fee to it.

| Earlier support | Block rule | Required E0 rows | $10^9\mathbb E[1_{R_2}D]$ | $10^9\Pr[H_3]$ |
|---|---|---|---:|---:|
| General | Eleven | None | 13,796 | 3,354,647 |
| General | Split | None | 5,506 | 2,844,177 |
| General | Twelve | 60 | 632 | 2,609,160 |
| General | All thirteen | 60–64 | 27 | 2,202,980 |
| Even | Eleven | None | 6,735 | 3,073,347 |
| Even | Split | None | 2,674 | 2,607,944 |
| Even | Twelve | 60 | 249 | 2,395,082 |
| Even | All thirteen | 60–64 | 12 | 2,029,979 |

The estimate applies in particular under the existing [fullcost/inputs.md](../fullcost/inputs.md) conditions. For the general split rule the earlier bounds from [fullcost/README.md](../fullcost/README.md) were 45,182 and 3,611,069 ppb. The improvement uses the high digit's actual remainder on the same draw. It introduces no new joint source test. The sampler does not evaluate these proof conditions.

Apply the thirteen-block line to [the count over all canonical tables](../earlywide/all.md) without changing its exceptional set. The resulting bounds are **27 parts per billion** for the original expected charge and **0.002202980** for exhaustion, for every ordinary query outside the stated fraction below $2^{-147721}$. The local count there uses the general split line. For the [explicit family of 94,143,178,827 tables](../fullcost/inputs.md#explicit-tables-with-equal-or-opposite-rows) the even split line gives **2,674 parts per billion** and **0.002607944** for every ordinary query. At the zero query its stronger source tests give **12 parts per billion** and **0.002029979**.

### Required comparisons

The following are the probabilistic inputs to this estimate.

* Use the 39 image-group comparisons of [signed/README.md](../signed/README.md) and [signed/credit.md](../signed/credit.md), including their structural zero and zero-half conventions, on a common reached submeasure. Use the original upper bounds on both denominators. The direct guard and response denominator differ.
* In each physical column choose the blocks of [fullcost/estimates.md](../fullcost/estimates.md) from the input tests and the column. The eleven rule omits 22 and 23 from 16–28. Twelve omits 23 alone. Split omits 23 and also omits 22 if any $171(j-d)\bmod512\ge448$ for $d=0,1,2$. This gives eleven blocks in 192 columns and twelve in the remaining 320. All thirteen omits nothing.
* For $n$ chosen blocks use one projection of the $4n$ low and middle cells and, separately, one projection of the $2n$ high cells. Each comparison has independent uniform word sets on its own raw local fiber, with selection and digit-grid density bounded by $201/200$ on nonnegative averages. The two comparisons can be dependent. Neither requires the old inputs to be independent of the new ones.
* Use the old-cell energy and spectral upper means of [fullcost/estimates.md](../fullcost/estimates.md) and the new energy and maximum-frequency estimates of [jointcost/energy.md](../jointcost/energy.md). The even lines use the additional even support on the early E1 partials. Use the original four-coordinate opening moments, the parity exception and the source, witness and image exceptions of [fullcost/README.md](../fullcost/README.md). Their total selected allowance, including the direct guard exception, is $427\cdot10^{-12}$.
* For a different source class it suffices to establish these same inputs. [Repeated rows](repeated.md) explains how a single common T0 image gives the required earlier-energy estimates and the block-14 witness. It does not assert that every identical-row input has the other projections, early witnesses or image comparisons. If a proof only supplies a larger exceptional mass, replace the exception charge below accordingly.

## A high-digit inequality with the actual carry

For one passing scalar write $z=x+16y+256d$ with balanced digits in $[-8,7]$. Let $r=x+16y$. Direct expansion yields

$$
 272\big[5z^2+315(16y^2+x^2)-258048d^2\big]
  =(17z+63r)^2+80640(x-y)^2.
$$

Lean proves the identity and the nonnegative weighted sum in [CarryEnergy.lean](CarryEnergy.lean). The hypotheses of `AkitaCarryEnergy.weighted` are exact recombination at each index and nonnegative weights. The theorem works for any finite index set. The [axiom report](carry_axioms.log) includes the scalar center and the arithmetic after applying the norm triangle inequality.

In the **high input pair** let $Q$ be the sum of weighted raw squares, $H$ the high-digit energy, $M_H$ its carried-middle digit energy and $L_H$ its low-digit energy. They come from the same integer responses, while the two other physical pairs used in the column can have different responses. With weights one on multiples of four and two elsewhere,

$$
 H\le cQ+\frac5{4096}(16M_H+L_H),\qquad c=\frac5{258048}.
$$

On every prospective mask draw, including failures, use the residue definitions of [middlecost/middle.md](../middlecost/middle.md) for $M_H$ and the parity-centered $X_H=\sum_i w_i(x_i^2-22+p_i)$ with $p_i=z_i\bmod2$. Write $Y_H=M_H-9632$. On a pass $L_H\le9856+X_H$. Consequently the deterministic intercept is

$$
 h_0=\frac5{4096}(16\cdot9632+9856)=\frac{6405}{32}.
$$

The remaining signed terms are $5(16Y_H+X_H)/4096$. This keeps the ordinary first harmonic of the carried middle within the raw moment calculation.

## High center and fluctuations

Use the old and new mask sets and weighted Gram matrix of [fullcost/estimates.md](../fullcost/estimates.md). Let $U_o,U_n$ be the two input energies, $R_o$ the old spectral norm, and $Z_n$ the largest new spectral sum. Center the raw high quadratic at its actual colex mean. Write $A$ for the scaled off-diagonal form on old-old edges, $B$ for the remaining scaled edges, and $I$ for the scaled centered diagonal. The scaled forms use the same $c$ as above. The colex residue count bound gives

$$
 h=h_0+\xi(U_o+U_n),\quad \xi=54.408c=2267/2150400,\quad
 H\le h+A+B+I+\frac5{4096}(16Y_H+X_H).
$$

Set $k=7.212c=601/4300800$, $a=kR_o$, $b=k\sqrt{(2U_o+U_n)Z_n}$, $\eta=1.774$. Since $7.212^2\ge52$, the two trace bounds of [jointcost/masks.md](../jointcost/masks.md) and the old and new fourth-power comparisons of [mixedcost/README.md](../mixedcost/README.md) and [fullcost/estimates.md](../fullcost/estimates.md) give

$$
 \|A\|_{2,m}\le a,\quad \|A\|_{4,m}\le\eta a,\quad
 \|B\|_{4,m}\le\eta b,\quad \|I\|_{4,m}\le11.
$$

The mask subscript means the one raw proposal at this prefix. The old-edge and remaining-edge restrictions preserve the simultaneous shift action used for the two fourth norms. The diagonal is exactly at the scale of [mixedcost/README.md](../mixedcost/README.md). No approximation to the support law enters this change.

## Using the high projection twice

Use the positive bounds $f_r(p)$ of [jointcost/masks.md](../jointcost/masks.md) with $n$ new blocks, as in [fullcost/estimates.md](../fullcost/estimates.md). They bound the conditional prefix second norms of the absolute character envelopes on every reached event of mass $p$. The envelopes bound the raw moments conditional on any old masks, with the low and middle parities fixed before averaging the signs. The same $f_4(p)$ bounds the conditional averages of $\mathbb E_mY_H^4$ and $\mathbb E_mX_H^4$ **separately**.

To see this, use the high input projection alone. In the four-channel coefficient sum of [middlecost/middle.md](../middlecost/middle.md), retain only terms where both low channels have power zero. Their degree-zero coefficient is one. The nonconstant location count, largest per-channel count and all matched-label factors stay those of the retained two middle channels. Every term discarded is nonnegative. These retained coefficients therefore bound the two-channel carried-middle calculation on the high projection. Retain the two low channels instead to bound the parity-centered low calculation on the very same high projection. This argument works for every allowed prefix exponent before taking a minimum. It does not replace the actual high residues by independent digits in the raw proposal.

Let $E$ be an event of mass $p$ in the earlier prefix law with the usual zero extension off the good branch. For either high residue variable $V$ the event average of $\|V\|_{4,m}$ is at most $f_4(p)^{1/4}$ by Jensen. At the prefix first apply the triangle inequality. The extra contribution to the event average of the fourth norm is therefore at most

$$
 \frac{85}{4096} f_4(p)^{1/4}.
$$

The calculation never multiplies the two projection laws or conditions one projection on the success of the other.

## Combined norm and original prices

Write $Y$ for the two parity-centered low channels plus the two centered carried-middle channels on the ordinary low and middle pairs. Let $J$ restore the low parity, and $O$ be the opening deviation, zero on columns without an opening. The existing parity proof gives $\|J\|_{4,m}\le19$ on the retained prefixes. Cap the binary contribution before integrating the point. With $s_j,c_i$ as in the original tariff, the passing column energy is at most $s_j+c_i+h+T$, where

$$
 T=Y+A+O+B+I+J+\frac5{4096}(16Y_H+X_H).
$$

For the event bounds use $d_j(p)\ge(\mathbb E[1_Ga^{2j}\mid E])^{1/2}$ and $b_p$ an upper mean for $1_G b$, obtained by the old grid construction in [jointcost/energy.md](../jointcost/energy.md) scaled by $k$. Condition on the old masks in $Y+A$, then use Cauchy on the prefix event. With $\mu,v,w,f=f_1,f_2,f_3,f_4$ the second and fourth upper bounds are

$$
 s=v+2\mu d_1+d_2,\qquad
 q=f+4wd_1+6vd_2+4\eta^2\mu d_3+\eta^4d_2^2.
$$

Use $q'=q+.004q^{3/4}+6Ns+8N\cdot397\mu+3N^2$ with $N=157353$ in opening bands and $q'=q$ elsewhere. The upper mean of $\|T\|_{4,m}$ on the event is

$$
 (q')^{1/4}+\eta b_p+11+19+\frac{85}{4096}f^{1/4}.
$$

This uses the actual opening shared by all columns. The deterministic cap 41,000 follows from $|Y+J|\le38080$, the full off-diagonal fourth norm bounded by $\eta k\cdot60\cdot103000$, diagonal norm 11, opening norm 523 and high residues each bounded by 19,040. The high center is at most 1557.

Apply the original 76,272-shift tariff and the sorting argument in [signed/README.md](../signed/README.md) and [signed/credit.md](../signed/credit.md). Use $h-h_0$ as the nonnegative high variable with cap $1557-h_0$ and zero padding. Its upper means are $\xi(\bar U_o+\bar U_n)$. The 481-point projection from upper means onto decreasing lists is unchanged. At integration evaluate the old tariff bound at $\max(296,h_0+z)$ for a sorted height $z$. This only increases the price where $h<296$ and preserves the increasing convex upper comparison. The other three sorted factors are the fourth norm, the image cell price and the appropriate inverse denominator. The credited charge puts the positive part after taking the raw mean and subtracting $\beta_0V$ once. The direct charge uses the chord on exhaustion. Add $427\cdot10^{-12}$ at cost one for exhaustion and $5\gamma S/g$ for the expected $D$, plus $2^{-490}$ only for the direct retry term.

## Replay

Run [`bash run.sh`](run.sh) here. The script rebuilds the tariff in a private temporary directory. [carried.py](carried.py) computes the 48 profiles. [verify.py](verify.py) checks the scalar identity on all 4,096 triples, rejects reducing 315 to 313, and checks the embedding of both high-residue expansions. It reconstructs each profile from the existing old-scale inputs, checks every prefix inequality and integrates all 102 distinct cases in reverse with finer rounding. [The arithmetic log](verify.log) records the eight matching pairs of integer ceilings. The probability argument is a written reduction using the cited input estimates. It does not establish later-fold completeness or hold for every fixed root without the required comparisons.
