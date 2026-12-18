# L3 rejection accounting

## An improvement for every fixed honest input

Retain the [experiment and score $V$](../overlap/argument.md#scoring-a-history) and [the second score $R$, partition and losses](../overlap/marginals.md#statement). $J$ denotes reaching L3 and $H$ exhausting its 4,096 coefficient proposals. For **every** admitted root and ordinary query fixed independently of the setup and coins, with $U=\{0,\ldots,11,14,15,23,\ldots,29\}$,
$$
 \Pr[J\land H]\le \Pr[J\land V>3\cdot10^9\land R>5\cdot10^8]
      +\sum_{b\in U}\mathbb E[1_J L_b]+31/10^6 .
$$
The earlier allowance was 61 per million. The 21 losses, their fees, weights and the high-score event are identical in these two inequalities. The rate used for each part is fixed. Raise the exponent in [the fee computation](../overlap/budget_check.py#L65) from 13 to 14 for the 23 **covered** parts only. The denominator $\sum 1/r_i=8411/2640$ therefore stays the same. The 126 covered images have total weight $4088/8411$ and their exponential cost at the new fees falls by a factor two. Their cutoff charge stays fixed.

For clarity, let $\rho=q/(q-99\cdot1280)$ and let $p_0$ be the independent grid probability that one cell exceeds 7,616. At exponent $k$ the covered image contribution before first-passing transfer is at most
$$
 \rho\big(1008p_0+(4088/8411)2^{-k}\big).
$$
The underlying [per-part loss inequality](../overlap/marginals.md#one-test-per-part-of-a-block) allows distinct fees. The [column inequality](../overlap/marginals.md#returning-to-the-proposal-probability) uses just their total. The fixed, low and restored excess charges sum to $172644886112+42000000000+152\cdot961000000=360716886112$ before fees. See [responseSum](Ordinary.lean).

| Covered exponent | Total fees | Maximum bill | Additive allowance rounded up per trillion |
|---:|---:|---:|---:|
| 13 | 146,687,547,343 | 507,404,433,455 | 60,671,809 |
| **14** | **148,834,247,855** | **509,551,133,967** | **30,741,973** |
| 15 | 150,980,949,769 | 511,697,835,881 | 89,113,046,716 |

The table includes the earlier extra $52840/10^{12}$ allowance for using $V$ on the same history. The [exact check](prices.py) retains the earlier low, rank and opening charges, multiplies the preselection terms by 1.009 and adds $(\text{bill}/(512\cdot10^9))^{4096}$. The last line loses most of the margin for that power. No protocol parameter changes.

On the [four response tests](response.md#tests-on-the-root), delete blocks 6 through 9 from $U$ at an additional cost below 12 per million. Their loss weights are unchanged and still use exponent 13. Their total comparison cost is bounded by
$$
  1.009\left(2^{-123}+\rho\left[320p_0+
             \frac{3/16+1/10}{8411/2640}2^{-13}\right]\right)
  \le11118019/10^{12}.
$$
With the [two-weight tests for block 15](../puncture/loss.md) as well, delete that loss for another 43 per million. This leaves 16 losses and an allowance of 86 per million. If the [earlier full comparison](../fifteen/argument.md#cost-at-the-original-parameters) applies on the root, three per million suffices in place of 43.

## The spanning class

Use these sufficient root conditions.

* The columns on $L=\{1408,\ldots,2559\}$ span every column of $M$ over the base field with all polynomial coefficients retained. In particular the columns from 640 onward span in both large CRT factors.
* There is an active column between 43 and 169 inclusive and an active row between 990 and 1011 inclusive.
* For blocks 6 through 9 use either [response test](response.md#tests-on-the-root) at each required pair of block and row.

These conditions include the three [fixed examples](README.md#reconstructed-examples). They permit any fixed ordinary query. They are sufficient, and no estimate of their frequency among inputs is needed for the following implications.

The [spanning-tail partition](../overlap/marginals.md#six-unresolved-blocks-for-restricted-roots) gives 240 images in 24 whole blocks. The [middle activity result](../fifteen/argument.md#root-conditions-that-suffice) adds ten in block 15. The four response blocks add 40 and the [late part of block 29](boundary.md#six-outputs-with-a-root-test) adds six. These are local comparisons on uniform or zero branches, subject to the exceptional masses above. No claim of joint uniformity across the 296 images is necessary.

Use $R_{296}$ defined exactly as $R$ except that the first four rows of block 29 keep their actual 32 cell energies in columns 0 through 31. In particular, apply the same rules for eligible low groups, partial openings, binary digits, middle and high response digits and the same weighted positive excess. Then
$$
 \Pr[J\land H]\le\Pr[J\land R_{296}>5\cdot10^8]+2/10^6.
$$
If additionally using the [history test $G$](boundary.md#a-conditional-extension-for-the-first-four-outputs), a second inequality is
$$
 \Pr[J\land H]\le
 \Pr[J\land R_{296}>5\cdot10^8\land(\neg G\lor R>5\cdot10^8)]
 +5/10^6 .
$$
The second inequality is useful when the extra test removes more large scores than its price. Both still require bounding the displayed event.

## Justification of the two score tests

For the first bound take the old spanning partition for blocks 0 through 28 and one six-row part for the final block. Use exponent 20 for all covered parts. For the second bound include two extra parts of size two and use exponent 18 throughout. Block 29 uses only type-one cells. The rates for the six and two are 8 and 12 respectively. Recompute weights over all parts of the chosen plan.

If $R_{296}$ passes, leave the first four images of block 29 unchanged in the score. If $G$ holds and $R$ passes, use both extra parts and put all images at 4,816. In the second plan the original parts always pay their capped losses. Charge the two additional losses only on $G$. When relying on $R_{296}$ their omitted bills can be set to zero. Inserting these zero bills into the full partition gives zero loss for both omitted parts since each fee is $2836107603>2\cdot10^9/12$. The same capped-loss inequality therefore covers both choices with one bill limit. The cutoff rule is needed only for substituted cells. This is why no independence or selection factor for choosing the smaller passing score is needed. The five-slot bound remains valid on every column.

For $n$ images of a part, the same grid comparison costs at most $\rho(8np_0+w_i2^{-k})$ on the uniform branch. A zero source has zero loss. For the last two pairs use the bound jointly with $G$ and then drop the indicator after the local comparison. The weights sum to one. Thus for $m$ priced images the total image term before transfer is bounded by $\rho(8mp_0+2^{-k})$. The rank allowance in [the checker](prices.py) includes the original rank charges, six earlier rank bounds for blocks 23–28, and $2^{-123}+2^{-9999}+2^{-78}$ for the added blocks. The second plan adds $2^{-126}$ for the two pairs. The low and opening charges are unchanged.

| Plan | Exponent | Total fees | Maximum bill | Allowance rounded up per trillion |
|---|---:|---:|---:|---:|
| Keep four actual images | 20 | 146,927,988,634 | 507,644,874,746 | 1,728,629 |
| Also use $G$ | 18 | 147,274,353,702 | 507,991,239,814 | 4,615,792 |
| Same split, higher fees | 19 | 150,745,964,321 | 511,462,850,433 | 13,578,684,423 |

The [Lean lemmas](Ordinary.lean) give the bill sum, a common upper bound $4/10^9$ on the retry power for the chosen plans, and the two-score expectation implication with an explicit nonnegative error charge. The [exact fractions](prices.log) use the individual retry powers. The score tail, the charge comparison from the protocol and the choice of rank event are separate from those Lean lemmas.

## Energy bounds

For any root meeting the four response tests and the [six-output conditions](boundary.md#six-outputs-with-a-root-test), add those 46 images to the [126 original designated ones](../foldlaw/README.md). By the [exact energy comparisons](prices.log),
$$
    \Pr[J\land E_{172}>7504000]<2^{-89}.
$$
This adds four times 427,000 and once 265,000 to 5,531,000. For the spanning class the 29 full blocks and the six late rows give
$$
 \Pr[J\land E_{296}>12648000]<2^{-77},\qquad
 \Pr[J\land G\land E_{300}>12840000]<2^{-77}.
$$
The two pairs add 96,000 each. The [integer tail computation](../frequency/verify.py#L119) bounds each new part by $2^{-95}$ before rank errors and first-passing transfer. Sum the local errors and use the same union bound across blocks.
