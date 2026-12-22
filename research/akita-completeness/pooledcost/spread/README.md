# Eight-column opening charges and an omitted early row

Paths to earlier results in this section are relative to the [research directory](../../README.md).

The unrestricted class of all admitted tables remains open. The estimates below concern the original reached expectation for each fixed table in the indicated classes, including earlier selection, the shared ideal setup and all ordinary queries. They keep the direct 73,231-byte experiment of `historymass/README.md`, all thresholds and every retry. They use the written earlier physical comparisons cited in [the probability proof](proof.md) and [the input proof](families.md).

Let $D_*=10^9\mathbb E[1_{R_2}D]$ for the original charge in `residualrank/response.md`. The expectation integrates the positive part **after** the raw mean at each reached prefix.

| Fixed input condition | $D_*$ at most |
|---|---:|
| Every periodic family of `pairedlanes/README.md`, arbitrary lanes | 62,060 |
| The anchored signed repetitions in [the input proof](families.md), including $3^{2863043}$ concrete choices | 62,060 |
| `fullcost/inputs.md` conditions 1 and 2 with the pair test below | 62,060 |
| The same conditions and pair test after skipping one fixed early row | 86,105 |

The periodic ranges for the 2,560 digit columns, allowing a partial last period, are 1–10, 12, 14, 16, 18, 20, 24, 28, 32, 36 and 40 for identical nonzero rows. For admissible signed copies with signs repeating every 16 rows use 1–10, 12, 14, 16, 18, 20 and 32. The previous all-lane bound was 625,404 ppb.

For varying rows, conditions 1 and 2 are the tail repair and deficit test, the 44-label independence test in each column and the whole-label gains. Full rank on the last 1,152 columns in each large factor suffices. On one prospective L0 draw the joint probability of passing and failing any required pair test must be at most $2^{-64}$. Require rank two in each large factor for each pair of S1 response rows $r,r+4$ with $0\le r<56$. In the last line choose $a\in[0,60)$ before the experiment and omit all pairs touching row a. No five-row opening test or Boolean difference-span test is needed.

More generally, for a table satisfying just the two fixed-input conditions, let $p$ be the raw joint probability of L0 passage and any required pair failure. For every such table the corresponding ceiling above plus $(251/250)(5\gamma S/g)10^9p$ bounds $D_*$. This follows by dropping the failed pairs from the retained measure and paying $(251/250)5\gamma S/g<12.539$ on their raw mass, even leaving the $2^{-48}$ reserve intact. In particular $p\le3\cdot10^{-6}$ suffices for 99,675 ppb with all pairs, or $p\le10^{-6}$ for 98,644 ppb with one common omission.

These sufficient tests for p require probability bounds on the actual draw. The following are counting statements. An application can concentrate entirely on exceptions.

* Among all $q^{2^{30}}$ canonical tables, outside a fraction below $2^{-1056756}$, the 86,105 line holds at every ordinary query. The required pair tests then hold on every passing L0 tuple with one common choice of a. Here $q=2^{32}-99$.
* The 62,060 line holds outside a fraction below $2^{-927670}$ with a prospective mask allowance, or $2^{-796662}$ with every passing tuple. The older $27$ ppb result of `carriedcost/README.md` on its smaller class outside fraction $2^{-147721}$ still applies.
* With an arbitrary fixed exterior, two specified sets of 236,933 and 238,017 free field words give the 62,060 line outside respective fractions $2^{-496}$ and $2^{-504}$. The locations and proofs are in [families.md](families.md).

The 100,309 ppb diagnostic in `residualrank/response.md` covers three terms together. These results price the response alone. In the classes above, the older separate 39-group comparisons also permit the joint L3 bounds. For example, on the varying-row class the $0.003704842+D_*10^{-9}$ comparison of `repairclass/README.md` gives at most $0.003790947$ with one omitted row. On the periodic class the four-split $0.003703077+D_*10^{-9}$ comparison of `splitprice/README.md` gives at most $0.003765137$. The new anchored class has the whole-singleton comparison. No claim here concerns later searches or an end-to-end guarantee.

## Method and checks

Price the two difficult opening blocks as eight columns each before applying the credit. A new two-variable hinge test prices a heavy column against its seven neighbors on each image layer. It requires only that layer's projection. Four earlier low cells also improve single-channel terms in the whole-draw signed moments. A disjoint-pair count allows one common omitted row even across different mask tuples.

[The shared experiment](../../leanpool/experiment.py) runs `spread(work)` with the same tariff used by the statement check. It verifies the [input counts](families.log), [weak-block prices](weak.log), [scalar hinge distributions](spread.log), [60 omitted-row placements](bound.log) and [independent price calculations](verify_prices.log). It writes working files to a fresh temporary directory.

[ImageSpread.tail and price](../pool/modules/ImageSpread.lean) use the stopped proposal identity and the multiplier sign. The tail bound assumes a covering disjunction and eight-by-four marginal hinge means for a finite raw law. The price bound assumes the per-column proposal mean estimate and nonnegative additive fees. [OmittedRow.mass](../pool/modules/OmittedRow.lean) bounds the mass without a common omission by 3,136 times a uniform bound on a disjoint-pair event. The static tail is added separately. The physical comparisons, counts, moment bounds, arithmetic certificates and rearrangements are written mathematics and executable checks.

The remaining gap is uniform control of the projected image and early response laws when none of these tests holds. In particular the paired source argument cannot simply be applied to a rank-one row of support one. Most early pairs there are zero. The smaller ambient exception does not settle this. The sufficient raw statistic in `fourword/residual/README.md` is not used as an asserted probability estimate.
