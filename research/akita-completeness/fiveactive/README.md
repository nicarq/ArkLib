# Five late pairs and separate early comparisons

Fix the honest ideal setup law, an admitted root table and an ordinary query chosen before all coins. Use the [73,231-byte schedule](../refs/schedule-catalog.tsv#L94) and the [original response charge](../residualrank/response.md). The calculation bounds the entire $\mathbb E[1_{R_2} D]$. It keeps the shared proposal, pass test, first-success rule, actual carries, image multiplier, credit and pooled positive part.

All statements below require the 39 image comparisons of [signed/credit.md](../signed/credit.md) on the retained submeasure. The prices include $5\cdot10^{-12}$ of additional exceptional mass for obtaining these comparisons. No assumption of independence across these groups is used. Establishing the image comparisons for a particular family is a separate step. The two charges for the last search are alternatives. The direct one already includes the response.

## Bounds in parts per billion

Each early pair may use a separate exposure with the ten late cells. There is no assumption that all seven early pairs have a joint uniform law. The three-template improvement uses three uniform early products, each appearing four or five times.

| Early products | Earlier support | Opening condition | Expected response | Direct exhaustion | Response plus 3,704,842 |
|---|---|---|---:|---:|---:|
| Separate pairs | General | Four coordinates | 187,483 | 4,235,387 | 3,892,325 |
| Separate pairs | Even | Four coordinates | 136,532 | 3,871,174 | 3,841,374 |
| Separate pairs | General | Rank 6 | 267,920 | 4,322,165 | 3,972,762 |
| Separate pairs | Even | Rank 6 | 205,087 | 3,953,550 | 3,909,929 |
| Three templates | General | Four coordinates | 27,377 | 3,037,354 | 3,732,219 |
| Three templates | Even | Four coordinates | 18,173 | 2,770,450 | 3,723,015 |
| Three templates | General | Rank 6 | 63,457 | 3,106,877 | 3,768,299 |
| Three templates | Even | Rank 6 | 44,895 | 2,836,378 | 3,749,737 |
| Three templates | General | Rank 5 | 316,102 | 3,354,723 | 4,020,944 |
| Three templates | Even | Rank 5 | 287,748 | 3,074,926 | 3,992,590 |

“Four coordinates” assumes the original [opening moments](../shortspan/openings.md#why-four-columns-work) on all 240 columns. “Rank” uses the [input test](sources.md) and [opening estimate](opening.md) here. It allows incomplete projections in columns 96–111. The last column uses the [reserve conversion](../repairclass/README.md) whenever its image hypotheses hold. The full arithmetic including ranks 7, 8, 12 and 16 is in [audit.log](audit.log). With separate pairs and rank five the general response estimate is 560,559 ppb. This method does not certify the diagnostic for that case.

## A sufficient family for the response inputs

Repeat one nonzero admissible row at all 1,024 row indices. Its 2,560 polynomial entries follow a repeating pattern, truncated at the end. The period may be any positive integer through 40 with odd part at most nine. The [rank test](sources.md#the-root-test) uses only these entries. A rank of six suffices for either line with separate pairs. For period one use the three-template improvement when some coefficient of the common polynomial is nonzero modulo three. The even lines additionally require all exponents with nonzero coefficient to have residue below 16 modulo 32.

For instance, use the polynomial $\sum_{i=0}^{5}X^{33i}$ in every column of every row. Its six active lanes are the monomials $1,Y,\ldots,Y^5$. They meet the rank-six test. All nonzero base-128 digits are one, and recombination over five digits is within the centered interval. These inputs have the three-template even response estimate. Each of the 14 early cells samples one of only three products. The separate-pair calculation allows different entries within a period, subject to the same lane test.

More generally, [the price proof](moments.md) needs only the specified local comparisons and opening estimates. It never requires the high comparison to be independent of the other two projections. The [earlier energy proof](../carriedcost/repeated.md) uses one common image for all four copies of each old slot. This argument leaves arbitrary repeated rows with no suitable early pair comparisons or opening estimates unresolved. In particular five late pairs alone do not meet its hypotheses.

## Combining with the 300 images

At periods **1 through 10, 12, 14, 16, 18, 20, 24, 28 and 32**, the response conditions just described and either the [residue comparison](../signedcopies/tail29.md) or the [cyclic comparison](../cyclic29/README.md) apply together. The signs are constant. At rank at least six in the [two lane tests](sources.md#the-root-test), every such fixed admitted input and every ordinary query satisfy
$$
     \mathbb E[1_{R_2}D]\le267920\cdot10^{-9},\qquad
     \Pr[H_3]\le0.003972762 .
$$
This rank concerns two lists of lane polynomials modulo 19. The rank of the whole root matrix in either large field is one. For the six-lane example the even three-template line gives $44895\cdot10^{-9}$ and 0.002836378. Keeping only the first five of its lanes gives $287748\cdot10^{-9}$ and 0.003074926. The direct calculation is also the one that meets 0.004 in the general three-template rank-five case.

Use the selected image cost from [the residue proof](../signedcopies/tail29.md#joint-l3-cost) or [the cyclic proof](../cyclic29/README.md#from-increments-to-prices) below $4\cdot10^{-12}$. If either weak opening block 12 or 13 has zero source, all its raw E1 values vanish by recomposition. The early pair test gives a nonzero row in each block. Some Boolean lane and position therefore make a scalar partial nonzero. That scalar polynomial vanishes with probability at most $12/q^4$ before selection. These two costs plus the [uniform half-zero omission](../signed/credit.md#a-price-covering-every-assignment) fit the remaining $10^{-12}$. The reserve conversion still rounds to 3,704,842 ppb after all $5\cdot10^{-12}$ are added. As in [the structural zero convention](../fullcost/README.md), any other identically zero group may use zero centered upper deviation.

For periods 36 and 40 the [cyclic comparison](../cyclic29/README.md) gives two separate half laws for one output of block 29. Applying the displayed prices directly would require a whole law there. The [split calculation](../splitprice/README.md#repeated-rows-at-all-twenty-periods) instead bounds the response by 271,307 ppb and the joint probability by 0.003963555 for rank six or higher. It also lowers the joint bound for the first eighteen periods to 0.003960610.

## Verification

Run the shell script [run.sh](run.sh) with Python 3.11 or later. It expects the parent directory to contain the research sources, or the environment variable SRC to name that directory. It reconstructs the tariff, checks the scalar signs, the low reference, the rank examples and all 512 physical placements, then integrates the actual rates in two directions with different rounding. It compares the result to the saved arithmetic log. All proof steps use the prospective raw laws before earlier selection. The calculations introduce no additional test in the prover.
