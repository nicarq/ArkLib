# Charging two opening blocks against complementary ranks

Use the [placement and order of observation](../partials/exposure.md) with up to 23 inactive labels and deletion loss $\tau\le3$. Write T for the dual of the $T_0$ readings and Z for the dual supported below address 640. Within each of the ten bands of 64 big entries partition offsets into $J=[0,28)$ and $K=[28,64)$. Use $Z_J,Z_K$ for the corresponding supports across all bands. Put
$$
 1024\mu=\dim\pi_K(T\cap Z).
$$
Both the restriction to Z and this projection use whole big entries, so the image is linear over the two large factors separately. Thus $\mu\in\{0,1,2,3\}$ depends only on the request. The kernel on that space has dimension $1024(\tau-\mu)$.

## Block 14

One native component of $T\cap Z$ has rank at most one over its large field. If zero, single out target 0. Otherwise single out any target where a generator of this line is nonzero. This choice precedes the tape. Apply [the common-list calculation](../fullgroups/opening.md) unchanged to the other nine. Indeed a relation on them vanishes on the singled-out target, which kills that component. Use an aligned label in rows 78–95. There are fifty candidates by [the address check](third_addresses.log). The Boolean specialization, disjoint slope matrices and four-value list use the [same positions within the label](../fewrows/addresses.md#whole-groups-and-opening-rows).

For the remaining target compare each 64-word half. The two big entries holding the same row have offsets $2(r-64),2(r-64)+1$ in K. A hit after observing just $T_0$ projects to a space of dimension at most $1024\mu$. When $\mu\le2$ use the [single-position price at cap 2,048](../partials/price.md#a-single-position-under-the-projector-estimate). Otherwise omit this position, using the [class-three replacement](../overlap/price.md#the-new-column-payments). Its extra payment consists of the fixed increment and two copies of each of three whole partners and one joint-response partner at a **fixed** position in block 7 or 8. Use share $w_0=.003982$ on each and take the larger of the two response bounds componentwise. The whole partner groups may use different exposures.

## Block 15 with positive early rank

Keep the [definition of d and all rank cases](../partials/exposure.md#the-rank-of-the-early-readouts). When $d\ge2048$, use a joint comparison on all ten targets for each half. Replace the native 2,048 in the original calculation by 3,072. The resulting list cost is
$$
       10 q^{128}2^{8192}16^{9973+d}q^{-d}<2^{-5100}.
$$
When $d=1024$ the total of the pre-binary supported widths allowing the full low band is at most $3072+6646+1024=10742$. Still $4800+7000>10742$. Omit at most one target, retaining the previous loss below $2^{-60}$. Thus in both cases we can use ten single half bounds and at most one omission. The omitted partner payments use the broad comparison below.

## Block 15 with zero early rank

Now all readings on K in the [layout of block 15](../../fifteen/argument.md#the-two-raw-readouts) are fixed by $T_0$. Observe the same ordinary and binary products that determine the rest of S1. Let H be the full dual. We have
$$
 \dim(H\cap Z_J)
 \le\dim(T\cap Z_J)+6646+764
 \le 10482-1024\mu .
$$
Intersecting an enlarged space with a fixed support can add at most the dimension increment. Write $p_a$ for the dimension supported entirely on the J offsets of target a in H. These spaces have disjoint supports. Thus the sum of their dimensions is at most 10,482 when $\mu\le2$, and at most 7,410 when $\mu=3$.

At a **fixed** nonconstant output character on one half of target a, the K part of the pullback is already fixed. If a hit is possible, the J part must be in one affine translate of the supported space above. That translate is fixed before the point. Project onto the two big entries of an aligned row $96\le r\le108$ with a complete active label, of which at least one is available among 37 candidates. Undo the multiplier and the packing. Use the same chosen row for all targets and levels. Thus a hit requires membership in an affine space of dimension at most $p_a$ for the 4,096 logical digits.

* Through 508 use [the four short tests](../partials/exposure.md#a-short-test-for-width-at-most-508) with affine right-hand sides. Each right-hand side only multiplies an additive character by a fixed phase.
* At widths 509–2,849 add one dimension to span the translate linearly. Use [the projector bound](../partials/projection.md#conditional-bound) at a cap at least $p_a+1$. This gives a constant G and a coefficient D multiplying the **same** nonnegative random variable Y of raw mean at most one. The [phase bound](../partials/phase.md#algebra-of-the-three-variables) and its common exceptional set apply before point selection.
* At widths at least 2,850 omit the target. At most three targets can have this width.

## Using the observed widths

For the short test keep [the previous price](../partials/partial_price.log) with no partner increment. On an omission keep the increment $\delta\le.044410246$ and add twice each of its four partners. Otherwise apply the [column comparison](../taper/curve.md) in class three with the following cap and partner factor $\kappa$.

| Omitted count | Width | Projector cap | $\kappa$ |
|---|---:|---:|---:|
| 0–2 | 509–2599 | 2600 | 1.8 |
| 0–2 | 2600–2749 | 2750 | 1.8 |
| 0–2 | 2750–2849 | 2850 | 1.8 |
| 3 | 509–1932 | 2250 | 1.5 |

Indeed $10482-3\cdot2850=1932$. The choices are known at the pre-point transcript. The last sixteen rows of [tapers.txt](tapers.txt) use increasing cap order, with one quartic for each of digit levels 0, 1, 2 and a common one for 3–7. For a single doubled half let t be the threshold and let P be the nonnegative polynomial on its upper energy, constructed by [the interpolation argument](../taper/curve.md#a-nonnegative-price-on-a-full-interval). Use the exact independent-field mean M and the bound N on its nonconstant Fourier norm from [the upper half energies](../taper/planes.md#exact-arithmetic-and-the-physical-half). The constant contributes at most M even with the indicator. At nonconstant frequencies use $G+D Y$ before removing the indicator. Average the three entries
$$
                 t,\quad 1.000421(M+GN)/w_0,\quad 1.000421 DN/w_0
$$
over all eight levels. [The calculation](band_charges.log) uses both half comparisons separately. An omitted target adds only its fixed increment to this table before partner payments.

For potential partners use [the adaptive comparison](../fewrows/README.md#paying-for-the-responses-and-the-omissions) with the new response coefficients from [the three-bit estimate](spectrum.md) and the old share $3w_0/10$. Each target has three whole partners and one response partner in block 8 or 9. Add $\kappa-1$ times the sum of their thresholds to the target threshold, using $\kappa=3$ on omission. Different columns have disjoint partners. For the remainders pay two copies for all forty possible partners. This upper bound is valid even when all ten receive a fractional increment. The share is just a numerical choice of the partner threshold. No independence or count restriction is needed on the ten weights here.

For each omission count subtract 2,850 per omission from the budget. Add one target at a time, charging the bottom of its interval in width. Maximize the three totals separately, also over the counts. The threshold multiplies v. The second total multiplies $w_0$ after removing the retained test weight on the nonnegative prices. For the third, take the maximum **before** using the raw expectation of Y. The first two maxima dominate the positive-d thresholds and remainders, including one possible omission in the threshold. The [final sums](third_price.log) use one set of coefficients for every early rank, including all partner remainders once.
