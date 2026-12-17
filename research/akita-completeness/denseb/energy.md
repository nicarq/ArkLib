# Energy when both compression layers are live

[Input law](rank.md) · [Rational score program](bounds.py) · [Scores](results.json) · [Two-fold program](next.py) · [Results](next.json)

## The two live F segments

Use the [joint affine comparison](rank.md#using-the-actual-b2-value) before imposing any L3 success test. Its exception costs less than $2^{-505}$ once. Fix the independent B2 pair. The first F bits at $J_1=[80,144)$ and the second F bits at $J_2=[208,240)$ in S3 row 11 are now fixed. The other suffix bits are fixed by D2. This order makes the bounds uniform in both F segments. Write $J=J_1\cup J_2$. Replace the distinct active high T2 scalars by independent balanced digits, with the [previous cost](../law/energy.md#reference-law) $\delta\le1.0004$. Keep every copy. There are 504 positions receiving fresh inputs. Eight receive none, 120 receive one, 272 receive two and 112 receive three. The repeated case has 40 disjoint pairs of positions sharing one vector each.

The [earlier Gram expansion](../law/energy.md#trace-and-sign-fluctuation) uses unwrapped response score $W$ with weights $1,2,2,2$. Let $V$ be the mean weighted shift matrix with F zeroed and $B$ the F contribution. Before choosing L3 masks, the latter can be treated as deterministic in the comparison. Its nonzero columns occur only among the 128 shifts of row 11. Each has squared norm at most $C=392\cdot96$. Their support is disjoint from that of the row-11 columns of $V$. Add $31C$ to the upper trace $h$. The centered digit-square fluctuation still uses variance $1513/4$ per logical square.

The [integer Gram computation](moments.cpp) provides squared off-diagonal Frobenius norms for all shifts, the first eleven rows only, and the restriction to $J$. The program uses twice the mean vectors so each raw result is divided by 16. Denote those three squared norms by $f,f_0,f_J$. On the restricted mean matrix the squared operator norm is at most the largest diagonal entry plus $\sqrt{f_J}$, bounded in the program by $L$. Therefore the off-diagonal perturbation of the mean Gram matrix has squared norm at most
$$
 d=2\cdot128 C L+128\cdot127 C^2.
$$
Only entries meeting row 11 change. Use $f_0+(\sqrt{f-f_0}+\sqrt d)^2$ in place of $f$. This avoids increasing the other 11 rows' contribution.

For the centered random linear and quadratic terms retain the earlier variance estimate. Only the linear terms involving the row-11 mean need an extra allowance. Its new part is on $J$, disjoint from the old one. Row 11 has no fresh position there and shares no digits with other rows. If $m$ counts random vector occurrences on $J$, the additional squared sum is bounded by
$$
 2\cdot4\cdot(85/4)\cdot392m\cdot128^2 .
$$
The factors are the two orders, the squared packing-and-weight operator bound, digit variance, the added squared mean per overlap and the number of shift pairs. Use the [exact colex pair inclusion maximum](bounds.py), then the sign and trace variance decomposition and the one-sided second moment inequality as in the [earlier proof](../law/energy.md). This bounds one-proposal excess by $v/(v+(w-h)^2)$ in the reference measure. Nothing presumes independent shifts across the 512 positions.

## A histogram bound that retains typical columns

The earlier method replaced every column by a high quantile simultaneously. Instead let $r(e)$ be the nondecreasing [tabulated scaled failure price](../law/rejection.txt) from the [cubic hinge calculation](../joint/admission.md). For energies $e_j$ the one-draw rejection probability is at most $\sum_j r(e_j)/512$. Round each energy upwards on the grid. At $n_j$ fresh vectors its mean upper bound $\mu_j$ uses the fixed energy, $224\cdot21.5 n_j$ and up to 224 extra on $J$. Use variance $v_j=416(1513/4)n_j$ and largest positive increment 85.

The [histogram program](histogram.py) starts at the first tabulated grid point at least $\mu_j$. With $a=e-\mu_j\ge0$ use the Bernstein exponent $b_j(e)=a^2/(2(v_j+85a/3))$. Stop at the first point with exponent at least 20, paying $504e^{-20}$ for any truncation. Fixed columns need no tail term. For the capped price $R_j$, sum the initial $e^{4r(e)}$ and the successive positive increases of this exponential multiplied by upper tail bounds $e^{-b_j(e)}$. This bounds $\mathbb E e^{4R_j}$ by $M_j$. Rounding the exponent down to tenths and rounding the exponential prices upward is valid by applying the telescoping calculation to the upward staircase itself.

Conditioning on B2, different positions are independent except for the 40 disjoint pairs. Cauchy–Schwarz for each such pair and a separate square-root bound for every singleton give
$$
 \mathbb E\exp(2\textstyle\sum_j R_j)\le\prod_j M_j^{1/2}.
$$
The exact integer comparison checks $\prod M_j\le\exp(4\cdot512\cdot0.28-36)$. Thus outside mass $504e^{-20}+e^{-18}$ in the reference measure, the actual single-proposal rejection bound is at most 0.28. This is an upper bound on a conditional probability, not an observed rate. At a passing witness, sum the geometric sequence to charge any selected proposal event by at most $1/0.72$ times its one-draw probability. Exhaustion costs at most $2^{-512}$. In total, for $w>h$,
$$
 \Pr[\text{rank test fails or no selection or selected } W>w]
 \le 2^{-505}+\delta\left(504e^{-20}+e^{-18}+2^{-512}
 +\frac{v}{0.72(v+(w-h)^2)}\right).
$$

## A larger analytical score window at the existing size

Keep the event with $W\le1,300,000,000$. Write $U,H$ for the weighted two response planes and $T$ for the digit energy of the 96 images. From $1024H\le W+U+2\sqrt{WU}$ and $2\sqrt{WU}\le W/11+11U$,
$$
 U+H+T\le (1+12/1024)U+12W/(11\cdot1024)+T.
$$
The L4 energy target is 24,900,000. Reserve 1,730,000 for the twelve partials and 49,152 for the binary suffix. Apply one exponential inequality to the right-hand side. Use the [one-mask bound](../law/next.md#response-digits-and-images) $f(t)$ for $X_j=(U_j-19152)/38192$, and $t=7/5$, $\theta=t/(38192(1+12/1024))$. The factor for the covered positions is at most $f(t)^{424}f(2t)^{40}$. The eight uncovered positions each cost the full excess 38,192.

Conditional on the earlier data, B2 and the passing rank test, $T$ is a sum of independent weighted scalar costs. As [checked earlier](../law/next.md), put $a=2^{32}/q$, $\mu_T=96\cdot115248a$, $V_T=96\cdot416a(141183/4)$. Use the centered exponential factor $\exp(V_T\theta^2/(2(1-2052\theta/3)))$, including the weight-two radius 2,052. Integrate this factor **before** dropping the rank indicator. Then apply the digit comparison and first-hit price. The [exact calculation](next.py) costs at most 129 parts per million for the response planes and images together.

The [shared endpoint argument](../law/next.md#all-partials-use-one-endpoint) applies unchanged after the independent B2 substitution. The fixed 768 coefficient tables are checked for affine classes. For each other row there are at least 40 fresh positions excluding copied blocks. A failure of this affine test costs less than $2^{-74}$. The partial-energy tail costs at most 1,464 parts per million. The [fixed-input L4 retry inequality](../fullrank/retries.md) costs at most three parts per million below the retained energy, assuming the earlier filtered sampler, covariance estimate and fresh nonce attempts. The raw-exception allowance is at most 3,250 parts per million for all examples reported here. Their sum with the affine exception is below 0.005. We have no such estimate for histories failing the earlier structural or numerical tests.
