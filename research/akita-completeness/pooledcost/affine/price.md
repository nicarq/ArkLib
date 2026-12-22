# A polynomial for the scaled image argument

Use [the fifteen simultaneous choices](../population/prices.md#new-supporting-inequalities) at $(\alpha,\ell)=(.795,.655)$ throughout. The reached response fee $X=\int\min(1,\Phi(\ell\mu))$ is at most .000548724 by the [no-weak-side calculation](../population/choices.log) for $\Delta\le19$, including its full loss. We evaluate $Y=\int\min(1,\Psi(\alpha A^*))$ directly with $A^*=B+C$, $B=19190611/32000000$. Here C includes the centered scores of **all** 300 images with the designated [structural zeros enlarged](../population/prices.md#the-designated-row-also-limits-the-image-sum).

## The common polynomial

Write $\Psi$ as the [maximum of the same 31 lines](../bridge/comparison.md#one-supporting-line-for-the-full-sum) $l+mx$. Take
$$
 P(x)=10^{-15}(116243088259+104826120066x+20953746057x^2+228456397x^6).
$$
This polynomial is convex. For each line, [tariff.py](tariff.py) checks via [interval](../bridge/schedule.py) that for all real x
$$
 P(x)\ge l+m\alpha(.600+x/20).
$$
Indeed the rational check brackets a point where $P'=m\alpha/20$ and compares the tangent at the left endpoint to this line at both endpoints. Thus $P\ge0$ as well. Selection of the coefficients by numerical optimization has no role in their validity.

For the earlier group majorants and the additional single-image tests let $C\le\sum_j(v_j+e_j)$ with $e_j\ge0$. Use weights $w_j>0$ with $\sum_jw_j\le1$. At a line active at $\alpha A^*$ apply the polynomial at $20v_j/w_j$ and at zero for unused weight. Since $B\le.600$ and $0\le m\alpha\le44$,
$$
 \Psi(\alpha A^*)\le P(0)(1-\textstyle\sum_jw_j)
       +\sum_j\big(w_jP(20v_j/w_j)+44 e_j\big).
$$
This is [ScaledLine.support](../pool/modules/ScaledLine.lean) with zero residual. The right side is nonnegative term by term. It can be clipped before integrating, including when charging exclusions. For a structural zero the same removal applies since raising the designated zero to 4816 still leaves a nonpositive centered score. Use the same [single-group comparisons](../bridge/comparison.md#comparison-on-the-original-output-law). The new nonnegative coefficients preserve the degree and Fourier estimates once the norms are recomputed.

## Positions and counts

Keep the [198 assignments](../bridge/README.md#what-to-measure). In blocks 0–5, 10 and 11 add the remaining four images. In 6–9 add all ten. These 72 images are fixed by the root. For each block order its ten targets by decreasing z as in [the boundary calculation](boundary.md). A first position is indexed by one.

* At $\delta_6=8$ use the [special quadratic](../lanes/README.md#a-lower-degree-price-for-two-targets) on both halves of each of the first two targets in block 6. This uses exponent 85 for both components.
* For every other new response target, use $|\mathrm{bias}|\le2^{-143}$ on both components. If the estimate on one component is weaker than $2^{-14}$ use the [ordinary half test](../deficit/README.md#two-half-tests-on-a-single-image). Otherwise use the [centered quadratic and correction](../bridge/comparison.md#the-tests).
* Keep all ten individual comparisons in blocks 14, 15 and 29 with exponents [96](../openings/opening.md), [100](../shifted/rotation.md) and [95](../coverage/last.md). Use the same [later exclusions](../coverage/partners.md) as at deficit six.

Choose bases of the two root row spaces. The omitted labels give [upper bounds on all local deficits](../deficit/README.md#which-response-images-to-split). [The layout](tariff.py) checks that the affected blocks for one omitted label are either a singleton or an adjacent pair on the cycle of length twelve. Enlarge a singleton to a pair, and pad to the cap with more pairs. Repetition is allowed. This suffices because the [split ceilings](tariff.log) are increasing in the local deficits, and the count in each block can be capped by the number of new images. Enumerating the multisets of edges produces 29 split profiles through seven, with at most nine splits. Through eight there are 58 profiles with at most twelve splits, including any special ones.

## Weights and losses

Use the [same integral weights](../lanes/README.md#assigning-costs) before normalization, with 779,460,356 reserved for the original and additional groups before any splits. On each split add the class increment $(3200000,1500000,1700000,1600000,5000000)_i$. On a special split add another 9,000,000. For the denominator maximize the sum of increments over the profiles and classes, allowing both special premiums at the cap eight. This gives 798,660,356 and 819,860,356. Use this common denominator for all weights on the corresponding row.

The [calculation](tariff.log) gives seven costs in billionths, rounded up separately for display.

1. Apply [fees](../bridge/allowance.py) to the earlier groups at the fraction $438513772/k$ of the new denominator k. This includes their window losses and unused weight within that fraction.
2. Start the remaining fraction at $P(0)$. Use the [unit increments](../residues/expanded.py) for the additional 102 images with the usual $44e_j$ correction, choosing the worst remaining classes per block.
3. Maximize the positive increase for ordinary splits over all profiles. [The reduction](../shifted/assignment.py) retains a positive allowance at 151 bits as well as charging the norm $2^{120}$ times $2^{-143}$ and the earlier transport.
4. Allow twice the largest additional positive increase of [the special price](../lanes/widths.py) over the ordinary payment in classes 1, 2 and 3 when the cap is eight.
5. Add the largest unsplit response Fourier error 72 times, even on the images already paid as splits.
6. Add the ten later Fourier errors for each of blocks 14, 15 and 29. For these all characters have the indicated bound.
7. Add $1.000421[50\cdot2^{-160}+10(2^{-34}+2\cdot2^{-41}+2^{-120})]$ for the [B0 comparisons](../shifted/rotation.md) in blocks 6–9 and 29 at $2^{-160}$ and in block 15 at $2^{-34}$, plus the two mask and point tests and the coordinate exclusion in [the last block](../coverage/last.md).

Round up once after adding exact rational costs. The image fee is at most .000311648 or .000333996 respectively. Apply the [joint inequality](README.md) including its own exceptions.
