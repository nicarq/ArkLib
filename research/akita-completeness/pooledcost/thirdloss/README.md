# Up to three lost ranks and 23 inactive labels

Fix an admitted input and ordinary query before the [shared ideal setup](../../historymass/README.md#experiment). Keep the [73,231-byte plan](../../refs/schedule-catalog.tsv#L94), including all six base-eight slots, masks, addresses, points, caps, stops, selection and retry rules. Write $H_3$ for reaching L3 and exhausting its 4,096 attempts. Let $\tau$ be the sum of the two field rank losses of the native matrix M on deleting columns 0–639.

For $\tau\le3$ and **at most 23 zero rows of M**, the probability of $H_3$ is at most **.003937927**. With all rows active it is at most **.003781862**. The missing labels may be anywhere. These are probabilities over the honest setup and draws without restrictions on early readout rank or realized energy. The [unrestricted question](../directscore/README.md) remains open.

## The 23 whole groups

Use the [complete label counts](../fewrows/addresses.md#whole-groups-and-opening-rows) and [ten-target comparison](../fullgroups/products.md) with $\dim(T\cap Z)\le3072$. Here T is the dual span of the native readings $T_0=MU$ and Z restricts support to the first 640 big entries of U.

* For blocks 0–5, 10 and 11 the list of size $L(3072)$ still satisfies $L(3072)^2/q^{2048}<2^{-12000}$. The two-mask calculation therefore costs at most $2^{-128}$ per block.
* Keep the [all-input comparison](../../exterior/argument.md#which-images-are-covered) on blocks 12, 13 and 16–22.
* For blocks 23–28 a readout of rank zero costs at most $8^{3072}q^{-2048}$ by the complete interior label in a whole row. At readout rank $d\ge1024$, a nonzero joint relation requires one active target. Project the space $T\cap Z$ onto that target's whole band. This projected space remains invariant under big negacyclic shifts and has dimension at most 3,072. The actual projected dual after the readings contains it with dimension increment at most d. If just one small sign is active on the chosen target, intersection with its paired space has dimension at most $1536+d$ by the [disjoint shift argument](../pairgrid/rows.md#how-many-equations-concern-one-target). This concerns the chosen band alone and allows arbitrary signs on the others. With both signs use $3072+d$. Thus the positive-rank list costs at most
$$
      q^{-d}\left(10q^{128}16^{3072+d}+20q^{64}256^{1536+d}\right).
$$
It decreases with d. The [integer check](third_addresses.py) bounds the sum of both losses by $2^{-10000}$ per block.

## The other seven groups

For blocks 6–9 use [three upper bits](spectrum.md) of the low response digits in the comparison on ten images. For blocks 14 and 15 use the [complementary dimensions](openings.md) of the native dual on the two parts of each band. The parameter $\mu$ there is the rank of the projection onto offsets 28–63, in units of 1,024. It is fixed by M.

For targets 4–9 of block 29 use [the two joint half comparisons](../fewrows/addresses.md#last-six-targets-of-block-29). Choose the large component with the smaller native loss, at most one. Thus one pivot slot suffices to determine the other three projected slots of a candidate tuple in row 108. The same short-pair test recovers the digits. The raw cost for failure of Y to be onto before ordinary readings is at most
$$
                   8^{2048}(2^{32}/q)^{2048}4^{-8192}.
$$
Keep the uniform reduction in one band and the prediction on 31 slots unchanged. For the dimension h of the high annihilator, the codimension t on the 31 slots and the rank r of Z in that argument, $h+t\le9718$ and $4r\ge8192-t\ge h-1526$. Use the list for Y with rank 1,024 at $h\le5100$ and that for Z with rank r otherwise. In either case 32 times the rank is at least $4096+4h+2500$. [The check](third_addresses.log) includes the six positions and gives selected loss below $2^{-1759}$.

For targets 0–3 of block 29 use [the pair of masks with a common suffix](ranks.md) and [the column inequality](../taper/curve.md) in class zero with $\kappa=8/5$. Use the first 28 rows of [the polynomial table](tapers.txt), four for each length 23–29 in increasing order, for levels 0, 1, 2 and the common levels 3–7. The [price calculation](band_charges.py) uses the first width table at target 0 and the second at each other target. The widths sum to at most 9,973. Maximizing the sum of thresholds and the sum of nonnegative test costs **separately** gives
$$
                  .038410387047 v+.026643573406 w_0 .
$$
Use $w_0=.003982$ and the retained mass $v=\int u$ from [the two-mean comparison](../eightrows/means.md). For the partners add three fifths of the previous whole-group prices for the fourteen positions in blocks 3, 10, 16 and 22. The joint test already gives images 98 and 99 weight $8/5$.

## Integrating the bounds

These three sets of columns for blocks 14, 15 and the first four of 29 have disjoint residues modulo 64. With the [original center](../bridge/README.md#what-to-measure) $B=19190611/32000000$, let z be the integral against u of the upper image sum after replacements less B. The [total calculation](third_price.log) allows $4\cdot10^{-9}w_0$ for hinge exceptions. Indeed the actual hinges on the comparison failures are bounded by 1,000 even counting partner multiplicities. There are at most 300 images with weight at most three, eight levels each, tariff below 200 and divisor at least $512\cdot4$. The [loss check](third_addresses.py) includes both common point exceptions and the earlier selection factor.

For $z\le av+bw_0$ the table gives upward-rounded coefficients and the resulting bounds on $\Pr[H_3]$.

| Native projection $\mu$ | a | b | All active | Up to 23 inactive |
|---|---:|---:|---:|---:|
| 0–2 | .347276971 | .097104203 | .003781862 | .003937927 |
| 3 | .348795053 | .091757077 | .003729715 | .003886573 |

Use [the retained supporting line](../fewrows/README.md#integrating-one-line)
$$
 \frac{158746444329}{160000000000}v-.79548(Bv+z)
                 \le .64(200/199)m ,
$$
with the [response estimates](../activity/README.md#arbitrary-placements-up-to-a-given-count-of-missing-labels) $m=.000919375$ and $.000977330$ respectively. After substitution the coefficient of v exceeds .237651187 in both cases. Divide, then add the earlier exclusions .000017923467 and the [new mask loss](weighted_list.log) .000000441399.

[MixedLane](../pool/modules/MixedLane.lean) checks the lift summation and numerical weights, [DigitOverlap](../pool/modules/DigitOverlap.lean) the digit-pair sum and rank implications, and [ThirdLoss](../pool/modules/ThirdLoss.lean) the width alternatives and final probability implications given their explicit hypotheses. The physical placement, probability and character estimates are written proofs with numerical checks. Run `bash pooledcost/check.sh --kernel` from the research root to replay.
