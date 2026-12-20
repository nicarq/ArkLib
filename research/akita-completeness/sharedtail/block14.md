# Ten more outputs when the interior images have rank

This argument extends the corrected layout in `akita-l3-column-marginal`, commits `7499a16bd` and `033ad2ea3`, especially `columnlaw/eqweights/layout/layout.md`, Lemma P and Theorem T. It uses [the one-word estimate and multilinear zero count](../columnlaw/eqweights/eqweights.md#2-the-word-multiplier), and the [character expansion of a linear output depending on the opening](../columnlaw/point/point.md#52-block-14). The single-group layout in the earlier Theorem 1 is superseded. The extension below prices the ten outputs together, including matrix row zero, after exposing all of the half-full row.

## Result

Use [the same experiment and signed scores](README.md#the-original-trial). One block-14 image contributes eight cells of energy $X_{ad}$, with $a=0,\ldots,9$ the setup row and $d=0,\ldots,7$ the digit plane. All are in band 3. Write
$$
 Z=3\sum_{a,d}(X_{ad}-4816).
$$
Here a zero image retains its negative contribution. Under the rank test below,
$$
 \Pr[R_2,|Z|\ge150000]\le 68\cdot10^{-9}.
$$
This is a joint upper tail of a score. No independence of this block from the other 140 images is asserted. Put $W_{150}=W-Z$. Combining the [two score events](SharedTail.lean) with [the general bound](score_tail.log) at $d=1500000$ gives
$$
 \Pr[R_2,F]\le94\cdot10^{-9}+\Pr[R_2,W_{150}\ge2347000].
$$
The remaining term includes all the nonlinear interactions and source costs. This is a reduction for a specified class. It gives neither the unconditional miss probability nor total variation bounds on ten whole images.

## A test on the root before setup

Index the [common tape](../retained/argument.md#one-block-at-a-time) by $U$ and let $T_0=MU$. Block 14 uses the packed digits of $E_1$ from rows 64–95, [512 words per row](../moving/points.hpp#L87). Its varying inputs come from $T_0[0..709]$. All earlier coins needed for the fixed terms can be held fixed independently of $U$ on the one-proposal experiment. Use the fresh twelve-coordinate point $\rho$ over $K=\mathbb F_{q^4}$, $Q=q^4$.

Select any nonempty set of $m$ rows from 66–95 in advance. Keep the indices $j$ whose **entire** interval $[16768+11j,16768+11(j+1))$ lies in one selected row of length 256. Expose all the other images among 0–709, including every boundary image. Denote their observation map by $L$. Require these two conditions.

1. On $\ker L$ the map to the kept images has full scalar rank, 2,048 per kept image. Equivalently the kept rows add their full number to the rank modulo the exposed rows in both big field factors.
2. The scalar rank of $L$ is at most $2048(2m-1)$. It suffices that each big factor has exposed rank at most $2m-1$.

These tests concern only the root. Rows outside the window are unrestricted. Exposed rows may have any dependencies allowed by the second condition. For the [identity example](../columnlaw/point/point.md#52-block-14) take rows 66–92. This keeps 604 independent images and exposes 36 nonzero images, below the limit of 53. Even though the exposure fixes the first twelve big tape entries, it does not fix the whole first matrix row, which occupies 64 entries. For a root independent on all 710 indices take 66–95, keeping 671 and exposing 39 against a limit of 59. The claim concerns admitted roots meeting the conditions. These linear examples alone do not prove admissibility.

## The exceptional list after exposure

Conditional on any attainable $L(U)$, the remaining tape is uniform on an affine fiber. Complete the kept field words to independent uniform coordinates on this fiber. All the other rows of $E_1$ used by the block are now fixed given $\rho$. Denote the selected openings by $v\in V=K^{128m}$. For each fixed $v$, the source $s(v)$ of 1,024 packed small entries is determined. The map $v\mapsto s(v)$ is injective by unpacking and digit recomposition. With $s(v)$ fixed the ten outputs $Y_v$ are affine functions of the independent coordinates.

Call $v$ exceptional if the linear part of $Y_v$ fails to be onto. A nonzero functional on the ten outputs then pulls back to the dual span of $L$. Choose one of its nonzero row components. Projection to that row leaves only this component, since the ten tape ranges are disjoint. There are at most $10q^{128}$ possible choices, regardless of the other components.

Write $D=\operatorname{rank}L$. The projected observation space has dimension at most $D$ and is stable under simultaneous rotation because we exposed **whole** products and projected to whole big entries. Apply the [two small-factor cases](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank).

* With both factors active, invert the row functional and packing. Pivot coordinates leave at most $16^D$ possible sources.
* With just one active, intersect with the paired subspace. The shift by 64 and [halfDimension](../frequency/Frequency.lean) bound the dimension by $\lfloor D/2\rfloor$. Undo the nonzero factor and change the projected coordinates by the [packedPair](../frequency/Frequency.lean) identity. Each pivot identifies a pair of logical digits, giving at most $256^{\lfloor D/2\rfloor}$ possibilities.

Thus the fraction of exceptional $v$ in the **uniform count** on $V$ is at most
$$
 \pi=\frac{10q^{128}16^{2048(2m-1)}}{q^{512m}} < 2^{-4091}.
$$
[interior.py](interior.py) checks every $1\le m\le30$. We do not assume $v$ uniform on actual histories.

## Pricing the nontrivial characters

Use the following estimates at fixed $\rho$ and fixed observation. For $0\le f\le M_f$ with normalized Fourier $\ell^1$ norm at most $L_f$, compare $\mathbb E f(Y_{v(U)})$ with the mean under a uniform ten-output vector. Expand $1_{v(U)=v}$ in characters of $V$ before summing over $v$. Its trivial character contributes exactly the uniform average over $v$ of $\mathbb E f(Y_v)$, with $Y_v$ evaluated on the entire affine fiber. This agrees with the desired mean on every nonexceptional $v$ and differs by at most $M_f\pi$ in total. For the remaining characters, expand $f$ as well. Each independent word has an arbitrary additional linear frequency from the output. Maximizing separately over that frequency bounds the error by $L_f\Gamma^*(\rho)$ as in [the opening argument](../columnlaw/point/point.md#52-block-14). Affine constants have modulus one.

Here is the layout calculation giving $1+\Gamma^*\le\prod_j(1+\gamma_j)$. For one kept image the digit $d$ of coefficient $256c+w$ lies in plane $11c+d$, in slot $\lfloor(11c+d)/8\rfloor$ at offset $256((11c+d)\bmod8)+w$. Group the eight in-slot planes at fixed row and fixed $\lfloor w/16\rfloor$. This gives 16 blocks per selected row. Each block has eight character coordinates $a_k\in K$. Distinct blocks use disjoint words. For a fixed word put $i=w\bmod16$, let $h$ be the within-row slot and $\beta_{h,i}$ its [multilinear weight](../columnlaw/point/point.md#12-the-partial-opening).

By [Lemma 1](../columnlaw/eqweights/eqweights.md#2-the-word-multiplier) a word contributes a mixture over free digit lengths $l$ with weights $p_l$. Its factors are $1-y_d$, where $y_d=(7/54)\sin^2(\pi s_d/q)$ and $s_d$ is the next phase minus eight times the current one. Put $c_d=(499/500)\sum_{l\ge d+2}p_l$. The mixture is bounded by $\prod_{d=0}^8(1-c_d y_d)$ since the difference is affine in each variable and [layout.py](layout.py) checks all 512 corners of the box $[0,7/54]^9$. Each factor has a nonnegative Fourier law on $\{-1,0,1\}$ with maximal atom $1-7c_d/108$.

Change variables to $a_0$ and $\delta_k=a_{k+1}-8a_k$, $k=0,\ldots,6$. Write $\tau$ for a fixed nonzero linear map $K\to\mathbb F_q$. The difference starting at in-slot plane $k<7$ is $\tau(\delta_k\beta_{h,i})$. The final type wraps to a new slot. Its phase is $\tau(a_0(\beta_{h+1,i}-8^8\beta_{h,i}))$ plus a translation determined by the seven differences. Sum this type over $a_0$ first. Fourier expansion and orthogonality leave only terms with zero net coefficient of $a_0$. Removing the translation can only increase this sum since all Fourier weights are nonnegative. The seven remaining sums now separate. Each of the eight factors is $1+\gamma_j$ with $\gamma_j$ the sum over the nonzero values of that one coordinate. The subtracted all-zero character has product one.

## Checking each factor

Take independent Fourier indices $\nu(h,i)$ with the three-point laws above, zero outside the difference positions. For a non-wrap type the resulting multilinear table is $\nu$ itself. For the wrap type it is $\nu(h-1,i)-8^8\nu(h,i)$ with zero endpoints, an injective map by recurrence. Orthogonality and [Lemma 3](../columnlaw/eqweights/eqweights.md#4-zeros-of-multilinear-polynomials) give
$$
 \mathbb E_\rho\gamma_j\le110/Q+(Q-1)\Pr[\nu=0]+12\Pr[\mathrm{Red}],
$$
where Red means a nonzero table with rank one for some split of the twelve bits. Indeed a product of multilinear polynomials factors across disjoint variable sets. The remaining irreducible polynomials have the stated zero count. A nonzero constant contributes a negative correction.

The following counts replace the degree estimate in the other branch. Assign each independent coordinate cost $b$ millibits where its maximal atom to the power 1,000 is at most $2^{-b}$. For a fixed subspace of dimension $d$, choose $d$ information coordinates. Conditional on these the rest are prescribed, costing at least the total minus $d\max b$. For a known codimension one may instead sum that many smallest costs. Round this lower cost down to whole bits.

* A single $i$ bit gives two independent halves with identical layout. By injectivity, rank one requires the first half zero or the second equal to zero or plus or minus the first. Each case costs at least half the total.
* A single $h$ bit in a non-wrap type gives the same four choices, now costing at least the cheaper half. For a wrap type there are 27 possible ratios including zero from the nine table values, plus the first-half-zero case. Exact sparse elimination computes the codimension on one $i$, repeated 16 times.
* If the smaller side has $a=2,\ldots,5$ bits, any nonzero column of length $2^a$ is one of at most $9^{2^a}$ vectors. Enumerate its value as a possible spanning direction. With that direction fixed the table lies in a subspace of dimension at most $2^{12-a}$. The preimage dimension cannot increase under an injective linear map.
* For a six-six split pick a side with an $i$ bit and orient it as the row index. The two 32-row slices at this bit use disjoint independent coordinates, even for wraps. The first slice is zero or it fixes the row direction of the second slice. The latter then has dimension at most 32. These alternatives cost at least half the total minus $32\max b$, with a factor two.

[The interior check](interior.log) evaluates all 30 rows and eight types. Each correction to $110/Q$ is below $2^{-130}$ and the total of the means over 16 blocks per row is below $2^{-109}$. Any subset inherits the total. For comparison, keeping all full words inside rows 66–92 as on the other branch gives [the stronger clipped multiplier figure](layout.log) $2^{-68.46}$ for multiplier $2^{41}$, using [productCap](SharedTail.lean). That figure is for the full-row product only.

## The score

The error above the reference plus $M_f\pi$ is bounded by both $M_f$ and $L_f\Gamma^*$. By [clippedComparison](SharedTail.lean) it is at most $(M_f+L_f)\sum_j\gamma_j$. This keeps the magnitude of the observable in the clipping step. For $f=Z^8$ the [digit spectrum bound](../excess/argument.md#the-digit-spectrum) and convolution give
$$
 M_f=(3\cdot80\cdot224\cdot43)^8,\qquad L_f=(3\cdot80\cdot224\cdot1200)^8.
$$
Under the uniform ten-output law, dominate the field digits by the full independent grid with density $q/(q-99\cdot1280)$. Compute the grid eighth moment by binomial convolution for the 2,560 weight-three and 7,680 weight-six centered squares. Hence
$$
 \mathbb E_{\rm raw} Z^8 \le
 \frac q{q-99\cdot1280}\mathbb E_{\rm grid}Z^8+M_f\,2^{-4091}+(M_f+L_f)\sum_j\mathbb E\gamma_j.
$$
The [integer calculation](interior.log) uses the unrounded sum. Apply the L0–L1 transfer $251/250$ to this nonnegative moment and divide by $150000^8$. This proves the stated bound subject to the prior word, spectrum, point, packing and selection results. Lean checks the product cap and final comparison. It does not check the entire character expansion or the rank argument.
