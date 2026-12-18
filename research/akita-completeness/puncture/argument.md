# Two different weights without a condition on the opening

## Experiment

Use the [30-variable direct fp32 experiment](../overlap/argument.md#statement-and-scope), the [corrected radices](../reference/model.py) and one ideal setup tape with repeated addresses identified. Fix an admitted root and an ordinary query independently of that tape and the proposal coins. All choices below depend only on the root. Work first with one proposal at each early stage. Keep a passing L0 proposal when using the response identities. Drop later stopping conditions for upper bounds and [transfer to first-passing draws](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once at the end. Write $J$ for reaching L3.

Under the tests below, for $E_{15}$ the packed energy in the ten block 15 T2 images,
$$
   \Pr[J\land E_{15}>427000]<2^{-94},\qquad
   \Pr[J\land E_{136}>5958000]<2^{-89}.
$$
$E_{136}$ adds the [126 earlier designated images](../foldlaw/README.md). These are joint probabilities averaged over setup and proposals. They do not bound rejection for every conditional history.

## Tests on the root

Let $q=2^{32}-99$, $F=\mathbb F_q$, $R=F[Z]/(Z^{2048}+1)$ and $P_d=F[Z]_{\le d}$. Use the [same root matrix and address convention](../quotient/argument.md#address-and-rank-tests). The $1024\times2560$ matrix $M$ of root digit polynomials gives $T_0=MU$ on the ideal tape $U$. Write
$$
 L=\{1408,\ldots,2559\},\quad H_a=64a+\{36,\ldots,43\},\quad
 t_a=\mathrm{rank}_F M[:,L\cup H_a]-\mathrm{rank}_F M[:,L],
 \qquad m_a=2t_a+10\mathbf1_{\{a<4\}}
$$
for $0\le a<10$. These ranks use all polynomial coefficients over the base field. A column is repairable if it is in the base-field span of the columns on $L$.

* Keep the anchor test. Some fixed active column $k_0$ has all six slots $6k_0,\ldots,6k_0+5$ in $[256,511]$. Each of the six addresses after subtracting 256 is repairable.
* A helper is an index $59\le s<128$ with $11s,\ldots,11s+10$ repairable. In each row select zero or one helper in advance. Count $r_a$ [locally distinct nonzero bands](../quotient/local.md#which-equalities-suffice) on the strip's positions $\{\lfloor j/11\rfloor:j\in H_a\}$ together with the selected helper if any. Count representatives by equality of rows at these positions. The eight full bands can all be different.
* Use any line of this table for **each** row. A smaller band count is allowed when the required images exist.

| $m_a$ | Maximum $r_a$ | Required at the helper |
|---:|---:|---|
| At most 10 | 8 | None |
| 12 | 6 | None |
| 12 | 7 | One uniform image |
| 12 | 8 | Two distinct nonzero multiples of one uniform image, or two jointly uniform images |
| 14 | 2 | None |
| 14 | 3 | One uniform image |
| 14 | 4 | Either pair test |
| 14 | 5 | [Three images $-X,X,2X$](five.md) for uniform $X$ |

A helper image is $T_0[128b+s]$ for a band $b$. Uniformity is on the original tape, before observing $T_0$. One unit in the generating row suffices. The proportional case allows any nonzero distinct scalars in $F$. Divide by the first to write the two images as $X,\alpha X$ with $\alpha\ne0,1$. For the independent case, rank two in each large CRT factor suffices. In particular, any two distinct nonzero scalar rows at one helper pass one of the pair tests. The other bands can be dependent in any way. The conditions impose no restrictions on the ordinary opening, even when the helper sees only zero chunks and D0 is nonzero elsewhere.

## Why only 48 coefficients per row matter

On a good final observation fiber we seek surjectivity for every projection onto **at most 48 raw output coefficients in each of the ten rows simultaneously**. This gives uniformity for any such projection by equal fiber sizes. The [degree-48 test](energy.md) uses only these projections. Individual uniform row marginals alone would be insufficient.

Use the [block 15 observation order](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). Fix the independent coins. For a passing L0 proposal the anchor slots all vanish only on an event of joint mass at most $2^{-128}$ by [the mask argument](../fifteen/argument.md#root-conditions-that-suffice). Otherwise $Y=T_1[1]$ is uniform given $T_0$. Indeed a nonzero short response digit multiplier is a unit in both large factors. A change at its address can be repaired on $L$ without changing $T_0$, and $Y$ does not read $L$. Use this conditional law **before** fixing any T1 values or opening and compression products. All helper spaces below depend only on $T_0$ and fixed data.

Once the earlier observations have been fixed in order, the possible tapes form a uniform affine fiber. The ten target products are affine there. A failure of projected surjectivity gives a nonzero output functional supported on the selected coordinates whose pullback belongs to the earlier observation span. Choose one active row $a$. On $H_a$ its multiplier sees the packed digits of the same $Y$. All other output rows vanish on this strip, on the helper and on $L$. Consequently one need only count the possible multipliers on this one row. No factor for the choices of supports in nine other rows is needed.

Use the [repaired variations](../quotient/argument.md#variations-and-the-observation-space) on this strip and helper. The $t_a$ column relations give $t_a$ big equations. On their kernel the repair cancels $T_0$ and the ordinary response quotient coefficientwise. The binary products read only addresses below 32. The five early T1 observations cost at most five big entries for $a<4$ and zero otherwise. Local equality of bands applies only to the changes used in this test. Keep **all 511 coefficients of D0**, with no savings from its values. The observation dimension is at most
$$
                   D=1024m_a+511r_a+511 .
$$

Let $C$ be the subspace of actual joint helper changes with arbitrary degree-at-most-255 multipliers on its 88 pieces. Let $S$ use degree at most 191. Write $g,h$ for lower bounds on their dimensions. The target vanishes on those variations, so its representing functional annihilates $C$. In particular it annihilates the simultaneous changes to the opening. The estimates below project these changes onto selected B0 components only to **lower bound** their dimensions. D0 is still present. A shift by 64 of a short multiplier fits in the long space, giving $(T-\sigma I)S\subseteq C$ for the [paired dimension argument](../quotient/argument.md#why-the-short-space-matters). Thus the two-factor and one-factor list dimensions are bounded by
$$
           u=D-g,\qquad w=\lfloor(D-h)/2\rfloor .
$$

Two nonzero row multipliers on the same field line give the same list test. Multiplication by a nonzero scalar can be absorbed in the representing functional on the observation space and preserves the paired constraint. Use $N(k)=(q^k-1)/(q-1)$ for the number of lines in $k$ coordinates, as in [projectiveCount](../defect/Defect.lean#L94). There are at most $\binom{128}{48}N(48)$ possible lines of weight at most 48. For a multiplier on one small CRT factor the coordinates come in pairs $(z,\sigma z)$ with $\sigma^2=-1$, hence at most 24 nonzero pairs. Use $2\binom{64}{24}N(24)$ in that case. These counts pad smaller supports with zeros. They are counts in the coefficient dual of the **raw** output before digit packing. The [packed list proof](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) gives $16^u$ possibilities for the strip digits in the first case and $256^w$ in the second. The digits determine $Y$. Dividing by $q^{2048}$ gives a per-row exception bounded by
$$
 q^{-2048}\left(\binom{128}{48}N(48)16^u+
                    2\binom{64}{24}N(24)256^w\right)<2^{-130}.
$$
The [integer check](dimensions.log) includes every line and both pair routes. The union over ten choices of the active row simultaneously rules out all bad projections. This reasoning uses no randomness conditional on a particular realized D0 value.

## Shift counts for a proportional pair

The helper contains eight chunks of 256 independent words of $X$. Its eleven planes are the [balanced radix-eight digits](../quotient/words.md#a-test-on-one-input-word). Recombining with $8^\ell$ gives the raw chunk $X_c$ in the first band and $\alpha X_c$ in the second. Applying the projection $(z_1,z_2)\mapsto z_2-\alpha z_1$ kills every such recombined change. It retains the ordinary shifts of the 88 polynomials whose coefficients are
$$
                 B_\ell(x)=D_\ell(\alpha x)-\alpha D_\ell(x).
$$
The ranks of the raw shifts and the projected shifts therefore add as lower bounds, even when they use the same pieces of tape. See [rankSplit](Puncture.lean). This also works with shortened multipliers.

For every prescribed vector of eleven values, a uniform field word passes the residual test with probability at most $4\cdot7^{10}/q<27/100$. Here is a direct argument. In any digit plane two different choices of input digit giving the same residual force $\alpha$ to be a ratio of two nonzero integers of magnitude at most seven. Outside these 70 ratios the digit is unique. For a ratio other than $\pm1$ the [finite check](verify.py) counts at most four choices among the 64 ordered digit pairs per prescribed residual. For $\alpha=-1$ the [opposite-sign recurrence](../strips/sign.md#the-joint-law-of-the-carries) gives at most seven choices per low plane given the preceding input digits. The previous carry is zero or one. A prescribed digit sum determines the next carry and excludes at least one of the eight possible digits. Any low ten-digit string has at most four centered lifts. This treats every nonzero field ratio except equality. Equality would make the residual identically zero.

For either family of polynomials let $d$ be the largest degree after dividing by their monic common gcd. With a per-word bound $p$ on the entire vector of planes,
$$
    \Pr[\text{all zero or }d<256-b]\le p^{256}+2^{255}p^{7b}.
$$
Indeed charge an all-zero first chunk, or fix that chunk and a nonzero plane in it. Its at most $2^{255}$ monic divisors include the common gcd. For fixed divisor $f$, every plane in the other seven chunks must lie in $fP_{255-b}\cap P_{255}$, of dimension at most $256-b$. Fix distinguishing coordinates for this one space, the same across planes. At all remaining positions the entire plane vector is prescribed. Independence is between words. For the raw family use one plane per chunk and $p=1/q,b=6$. For the projected family use $p=27/100,b=64$. The combined failure probability is below $2^{-400}$. This yields $d\ge250$ and $d\ge192$ respectively.

In a normalized family with gcd one, choose a maximal-degree member and a constant combination coprime to it. Each irreducible factor excludes one proper subspace and there are at most 255. The two polynomials with multipliers in $P_{n-1}$ span $n+\min(n,d)$ dimensions by the [product intersection calculation](../quotient/argument.md#the-raw-direction-and-the-remaining-polynomial-directions). Multiplication back by the gcd is injective. Therefore $g\ge506+448=954$ and $h\ge384+384=768$. With only one uniform band keep just the raw contribution. With no helper use zero for both.

## Two independent images

Use the first four chunks of the pair. The projection of the recombined variations contains the image of $z\in P_{255}^4$ under the two independent raw products. For nonzero $z$ of normalized maximum degree $d$, each product is uniform in a space of dimension $256+d$. This follows from the same coprime pair calculation applied to the multipliers $z$ and uniform raw polynomials. The two products are independent. At most $q^{256-d+4(d+1)}$ choices of $z$ arise by selecting its common factor and four normalized entries. The expected kernel size is at most
$$
          1+\sum_{d=0}^{255}q^{256-d+4(d+1)-2(256+d)} .
$$
Divide by $q^9$ to bound the probability of kernel dimension at least nine by $2^{-190}$. Thus $g\ge1016$ and shortening four multipliers loses at most $4\cdot64$ dimensions, giving $h\ge760$. Other bands and the opening impose no extra conditions.

## Transfer

The [five-class route](five.md) costs less than $2^{-159}$ for its helper. Counting an anchor exception once and up to ten copies of each applicable helper and row exception costs less than $2^{-126}$ in total. The [energy bound](energy.md) is below $2^{-95}$ on every good fiber. Drop all unnecessary later pass conditions for this nonnegative event. The first-passing comparison gives $1.009(2^{-126}+2^{-95})<2^{-94}$. A union with the older $2^{-90}$ bound gives the stated 136-image estimate. No cross-block independence is used. The nonlinear block loss needs a [separate polynomial bound](loss.md), since the earlier full-uniformity argument would require more coordinates.
