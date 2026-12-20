# The joint probability charge

For each fixed admitted root and ordinary query, in the [ideal honest experiment](../historymass/README.md#experiment) write $H_3$ for reaching L3 and exhausting all 4,096 attempts. The comparison gives
$$
  \Pr[H_3]\le 0.003899826+\mathcal L_{20}+\Delta_{104}+\mathbb E[1_{R_2}D].
$$
The sum of the last three terms may therefore be at most **100,174 parts per billion** for this bound to certify the 0.004 diagnostic. Its size is unresolved. Use the unchanged [73,231-byte plan](../refs/schedule-catalog.tsv#L94).

Keep the [miss prices](../residualrank/README.md#charging-the-comparisons) and [pooled response](../residualrank/response.md) with the same stops, repeated reads and first-success factors. Now take T to be **only the 20 positions in blocks 15 and 29**. With $F_j$ the failure of the [expanded two-block tests](ends.md), allowing a zero offer on a structural zero, the remaining term is
$$
 \mathcal L_{20} =
 \mathbb E\left[1_{R_2\cap G}\min\left(1,\sum_{j\in T}1_{F_j}A_j\right)\right].
$$
Here $A_j$ is the actual weighted price capped at one. $R_2$ denotes reaching L2 and G is the earlier good event. The other 104 positive excesses $\Delta_{104}$ keep their original definition with the updated reference offers. Each expectation uses the joint probability, without dividing by the probability of reaching L2.

In blocks 23–28 the remaining 36 positions now all have an offer or a paid exception. Use the comparisons for [rank zero](../projections/README.md), [rank one](../lateone/README.md), [higher ranks confined to one sign](../lateone/multibasis.md) and [both signs](../twolive/README.md). The last step uses the [label count](../lateone/dense.md). These proofs bound the cost of the comparisons. They do not require the probability of a particular rank to be small.

## Adding the families

Let F be the [selected Fourier weight](../frequencies/README.md) on the 36 positions. It already includes the ten physical rows and the early multiplier. Retain the previous [reference calculation](../faces/price.md) through its comparison terms. Add F times the sum of the following upper bounds, per fixed nonzero character. Use the entire indicated family in each row.

| Tests | Mean absolute bias |
|---|---:|
| [Slot equality](theorem.md) | $2^{-138}$ |
| [Rank three and four](ranks.md) | $2\cdot2^{-104}+2^{-128}+2^{-132}+0.72\cdot2^{-99}$ |
| [Two interiors and two endpoints](two.md) | $2^{-232}+2^{-166}+2^{-107}+2^{-105}$ |
| [Starting ranks](starting.md) | $0.796\cdot2^{-98}+2^{-184}+2^{-246}+2^{-493}$ |
| [Early endpoint](../deficient/endpoint.md), [linear modulation](../modulation/one.md) and [disjoint shifts](../deficient/disjoint_lifts.md) | $2^{-128}+20\cdot2^{-194}+2^{-368}+2^{-800}$ |
| [Simultaneous digit tests](../deficient/cube_forward.md) | $2^{-126}$ |

For the fractional coefficients, put $L=2\sum_{j=1}^3\binom{2048}{2j}$. The first upper bound follows from $7L B_8^{3072} < (0.72\cdot2^{-99})^{256}$ with [the counted $B_8$](../eighth/README.md). The second follows from $43\cdot2^{43}(19/25)^{4096}<(0.796\cdot2^{-98})^{16}$. These refinements keep the powers before rounding. Allow either orientation of ten split choices for the early endpoint line. The $2^{-128}$ monomial bound includes the single-interior uses of [the projection test](../deficient/interior_projection.md). They add at most fourteen fixed choices, one for each interior and sign, with no shift. The joint assignment count $2\cdot1024(q-1)+14$ is still below $2^{43}$ in [the tenth-moment estimate](../deficient/endpoint.md#a-full-monomial-pair).

The [single-pivot](../deficient/interior_projection.md#one-missing-pivot) and [lift](../deficient/two_lifts.md) comparisons also cost
$$
          F\,2^{-100} + 10(251/250)\,48\,2^{-50}.
$$
In the second term the [restricted norm](../deficient/factor.md) already covers the 160 positions. A comparison chosen from the observed directions gives the pointwise bound for that character. Use a fixed order to break ties before the relevant exposure. The pointwise bound therefore enters once, independent of the number of admissible partitions, pivots, lifts and orders. For estimates requiring the original tape average, first bound on the chosen event, then omit its indicator in the nonnegative moment and sum the assignments as specified in that estimate. This is why the finite monomial and direction costs enter even where there is a choice of proof.

The [local affine pairs](../deficient/monomial_graph.md) and [two-group version](../deficient/two_groups.md) cost $2^{-35}+2^{-34}$ **after** the Fourier, orientation and transfer factors. The second allowance includes [the sibling calculation](../twolive/sibling.md#arithmetic-and-controls). The remaining new exceptions fit in $2^{-60}$. The [path](../lateone/paths.md#cost) and [strip](../projections/strips.md#replay-and-price) comparisons use less than $2^{-66}+2^{-64}$. For the [largest layout counts](../projections/successor.md#charges) and [the transfer](../lateone/gap.md#replay-and-cost), even 128 families with $2^{67}$ specifications apiece at $2^{-137}$ and $2^{-3645}$ per test cost less than $2^{-62}$ after early selection. This permits a separate family per counting step. The [additional basis tests](../lateone/multibasis.md#verification-and-price) cost below $2^{-86}$ after selection. The activation and half-surjectivity exceptions at [the earlier observation](../shifts/argument.md#which-rows-are-active) and the single-slot tests of [the joint count](../lateone/joint.md#checks-and-costs) are smaller. Earlier allowances for the original windows are retained.

The [retained-rank comparison](../lateone/retained.md#prices) additionally uses less than $2^{-64}$ for the smaller observations and $2^{-96}$ for the rank and sweep tests. For the [other two-sign cases](../twolive/README.md) allow a further $2^{-84}$. Indeed the four [high-band](../lateone/circuits.md), [small-sign](../lateone/smaller.md), [three-pair](../lateone/threepair.md) and [weighted pair](../twolive/projective.md) families each have fewer than $2^{45}$ one-sign tests. So do the [single-endpoint](../twolive/minimum.md), [anchor](../twolive/positive.md), [cohort](../twolive/cohort.md) and [single-label](../twolive/twoedge.md#the-last-layout) tests. The [marked cases](../twolive/marked.md#replay) need fewer than $2^{47}$. Even 16 families at that larger count, including a second observation test costing $2^{-3645}$ per specification, fit the stated allowance at the $251/250$ transfer factor. The [different moving sets](../twolive/fourmoves.md#additional-price), [seven](../twolive/extra_cases/seven.md#prices) and [six projected interiors](../twolive/extra_cases/six.md) and [earlier rank five](../twolive/extra_cases/five/opposite.md) together cost less than $2^{-69}$ more. The arithmetic sums their actual specification counts, including the smaller observations, before applying the same selection multiplier. The final [exterior sweep](../lateone/exterior.md#replay-and-charges) and [inside sweep](../lateone/dense.md#independent-check-and-charges) cost less than $2^{-92}$ and $2^{-90}$ respectively after selection. All of these charges fit in the same $2^{-60}$ total for counted exceptions.

## Arithmetic

The [additional end-block tests](ends.md#cutoffs-and-price) add less than $79062\cdot10^{-15}$ in total. The [calculation](price.py) includes the full previous comparison fee in a combined cost below $139788128\cdot10^{-15}$ in probability units. It uses exact fractions until rounding the final price upward. If both remaining image costs vanish, [the raw sufficient test](../residualrank/response.md#integrating-the-test) accepts $D_0\le7995\cdot10^{-9}$. This is a threshold on a mean, with no estimate here that it holds. Use `bash check.sh` in this directory, or from `columnlaw/sparse` run `python3 -B ../../interiors/price.py` to reproduce [the arithmetic](price.log).
