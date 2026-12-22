# Simultaneous tests on the remaining images

Fix a reached L2 prefix before sampling the 30 masks and the single common point. Retain the guard and [designated row exceptions](../population/prices.md#the-designated-row-also-limits-the-image-sum), of total selected mass at most $2307/10^9$. Use the same charge S on a pass and the [same weighted comparison](../population/prices.md#the-shared-point) to the single-attempt rejection bound q, set to zero off a pass. Write
$$
 r=.997296,\quad \delta=1/65536,\quad
 m=2568200/94351,\quad \eta=1361998709/2000000000 .
$$
For these tests keep the single [208-image payment K](excess.md), at parameter 241 millionths.

## Subsets

Always use all groups from blocks 12, 13 and 16–28. Let J include these and any subset of the covered response groups. A whole comparison must be included or excluded as a unit. Write $n=150+k$ for the number of covered images used, $0\le k\le58$, $C_J$ for their signed adjusted sum and $R_J$ for the sum on the other $300-n$. Thus $A^*=B+C_J+R_J$ with $B=19190611/32000000$. Use the corresponding upper cutoff $c_J$ from [the table](menu.log). The `base` row applies to the old assignment of exactly six in every response block. That row allows .230757. The general row at 198 allows .242857. Using all 208 gives .249926.

By [the subset inequality](excess.md), $1+m(C_J-c_J)\le K$ simultaneously for every J. Optionally lower $c_J$ to $1/m+\sum_{g\in J}\min(z_g,t_g)$ for the proposal tests. This keeps each low observed contribution and does not affect the proof. The tables themselves require no such observations.

## Pointwise tests

Use the [one-proposal V](../proposal/README.md) and the [signed columns](../combined/README.md#what-to-measure) $Z'_J,Z_J$ with all images outside J in the respective sums. For any J and line below the price satisfies
$$
 S\le r+h+a(C_J-c_J),\qquad a\ge\eta .
$$
Use both sets of lines.

* For the [135 choices](../envelopes/proposal.md) write $(\lambda,u,d)$ for a triple and $(\alpha,\ell)$ for a pair. Set $a=.997u\alpha$ and $h=.997(\lambda\ell V+u\alpha(B+R_J+c_J)-d)$.
* For each of the [26 column choices](../combined/columns_paid.py) use the same exponent d, shift s, slope a, scale t and the recomputed intercept $b_k$ below. Take $h=b_k+ac_J+(tT_{d,s}(Z_J))^d-r$.

To recompute the intercept, keep the [single-column comparison](../combined/columns.md) and physical layout. In the 64 bands let f count images of blocks 6–9, 14, 15 and 29, and h count images from the eight response blocks. In a given band there are $f+j$ uncovered images with $0\le j\le h$. Their optional counts now sum to $80-k$. For each test apply the same maximum over splits as in the original calculation, reading the entry for $80-k$ in place of 32. Every designated row cell is still covered. Divide by 64 to get $b_k$. As a control [menu.py](menu.py) checks equality at 32 with the previous placement function. The first 26 radii in [each row](menu.log) use the same order as [OPTIONS](../combined/columns_paid.py). Each is rounded down at $b_k+ac_J+(tR)^d\le r$.

The proposal succeeds at this test if it passes and any h is nonpositive. For a partial payment on a pass take
$$
 F=\min(1,(m/\eta)(\min h)_+)
$$
with the minimum over all choices, including J. Take F zero on a failure. Since the base row has the original layout and a smaller cutoff, F is no larger than [the preceding payment](../envelopes/proposal.md) on every draw.

## Before drawing the point

Use the [seven-interval bound](../combined/point.md) with $p_m=\mathbb E_{\rm point}q^{4096}$. Subscript m here denotes the mask tuple. When $K<1$, every $C_J<c_J$. If $p_m>\delta$ the same fixed mask tuple satisfies
$$
 (tT_{d,s}(Z'_J))^d\ge r-b_k-a c_J + \gamma\log p_m
$$
on each interval, with its own coefficients. Compute $b_k$ from the opening guide costs by the same layout maximum. Keep the [original candidates](../combined/rates.txt) and add the [listed alternatives](early.txt) on the first two intervals. These reuse the two opening rates and change only a and t. Each line gives the endpoints, d, s, $10^4 a$ and $10^7 t$.

For each candidate first take the smaller of the two endpoint radii on its interval. The [concavity lemma](../pool/modules/RetryIntervals.lean) then gives that radius throughout the interval. Take the larger radius among the candidates for the same d and s on that interval, then the minimum across the seven intervals. The final twelve entries per row are the resulting positive integers $r_{J,d,s}$ in [the original order](../combined/prior.py). Use the tabulated cutoff in this calculation. We have $p_m\le\delta+L_m$ for
$$
 L_m=\min_{J,d,s}(T_{d,s}(Z'_J)/r_{J,d,s})^d .
$$
The point is absent. A choice of J at this step may use the prefix and masks. The previous `base` choices guarantee a pointwise improvement over the [earlier minimum](../envelopes/proposal.md#the-weighted-comparison).

## Paying once

For $K<1$ and a passing proposal with $F<1$ use a minimizing line in [FractionalPrice.price](../pool/modules/FractionalPrice.lean), with $x=C_J-c_J$. This yields
$$
 S\le r+(\eta/m)(K-1+F).
$$
At the fixed masks take $v=q^{4096}$ and $u=v1_{\{F<1\}}$. The [weighted survival argument](../envelopes/proposal.md#the-weighted-comparison) applies to this one u and S, even though J and the minimizing line can change with the point. Thus $p_m\le\delta+K f_m+\mathbb E_{\rm point}F$ with $f_m$ the probability of an L2 pass at these masks. Combining the bounds gives
$$
 p_m\le\delta+K f_m+\min\{L_m,\mathbb E_{\rm point} F\}.
$$
For the joint event with a successful test, use v restricted to that event. The same argument gives $\delta+K f_m$ there.

Average over the masks and use the [same selection step](../envelopes/proposal.md#transfer). The multiplier times the mean pass probability is at most one, hence the K term costs at most K. Pay one on $K\ge1$. The factor $200/199$ applies to the other two terms and the earlier transport $1.000421$ only to the nonnegative minimum when passing to one raw proposal per level. On earlier stops set that minimum to zero. This proves
$$
 \Pr[H_3]\le 2307/10^9+.000208194+
 \frac{200}{199}\left(1/65536+1.000421\,\mathbb E_{\rm raw}
       \min\{L_m,\mathbb E_{\rm point}F\}\right).
$$
For the joint event omit the minimum term. The [numerical implications](../pool/modules/CappedGroups.lean) use the unrounded constant on the right. In particular .003753712 for the raw expectation suffices. The last rows of [the table](menu.log) use only one of the terms from $L_m$. With j an additional independent uniform column, the condition is $\|(Z'_{J,j}-s)_+\|_d\le r_{J,d,s}\cdot.003753712^{1/d}$ on the raw law with the same stop convention. No independence of the energies in that column is needed.
