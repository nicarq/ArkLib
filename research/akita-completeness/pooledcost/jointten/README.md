# Four arbitrary images at the end

Fix any admitted request and ordinary query before the [shared ideal experiment](../../historymass/README.md#experiment). Use every original mask, point, address, stop, selection and retry rule, all six root response slots and the [73,231-byte plan](../../refs/schedule-catalog.tsv#L94). Assume all 1,024 rows of the native matrix M are active and deleting columns 0–639 lowers its two large-field ranks by **at most two in sum**. This includes every pair of ranks $(1,1)$ with no zero rows.

Let $H_3$ denote reaching L3 and exhausting the 4,096 attempts. Use the [early rank d](../partials/exposure.md#the-rank-of-the-early-readouts) on the selected L0 proposal. This is the scalar rank of the first four whole T1 images and the first half of the fifth on the kernel of the native observations. The estimates below put **no restriction on the realized energies**.

| Event | Probability upper bound |
|---|---:|
| $H_3$ and $d\ge2048$ | **.003787487** |
| $H_3$ and $d\ge1024$ | .005497876 |
| $H_3$ | .013804438 |

The first two rows are intersections on the original law. For any request satisfying the two fixed assumptions, .004 therefore follows if the raw mass of L0 passage and $d<2048$ is at most .000212423, by [first-passing transport](../guards.md). In particular the [spanning-tail and scalar support arguments](../../fifteen/argument.md#root-conditions-that-suffice) give $h\ge2$ and $f\ge2$ respectively under their stated root conditions. Both count increments from whole early products, and the mask exception costs at most $2^{-128}$. For example, take every row to be the same unit digit at column 1. Its response slots are at 6–11 in row 0, disjoint from column 1. Away from a zero response on this column there is a nonzero short multiplier, hence a unit in each large component, so $d\ge2048$. The unrestricted .004 bound remains open.

## Omitting four images

Use the [line comparison](../envelopes/history.md#common-bound) and the [designated energy adjustment](../population/prices.md#the-designated-row-also-limits-the-image-sum). Replace the image sum on columns containing any of the four targets 0–3 of block 29 by [the existing omission formula](../overlap/price.md#the-new-column-payments). These images 290–293 have four distinct residues modulo 64 and class zero. Every omitted plane can take its maximum energy. Each omission costs at most .066927237 in the center and adds two copies of the scores of its four partners. No upper-tail estimate on the omitted outputs enters the proof.

Count all sixteen partners. Four are in block 3, two in 9, two in 10, four in 16 and four in 22. The [joint response cost](response.md) triples the two positions in block 9. For the other fourteen count each subset of partners in one block jointly by its [whole comparison](../fullgroups/products.md). Both extra copies use this same estimate. Any omissions of block 15 below use disjoint residues. Add the comparison costs with their required multiplicities, even where they refer to the same group.

## Integrating the prices

Use the [two-mean argument](../eightrows/means.md) restricted to the event in the relevant row. Put $v=\int u$ for the retained mass with the point and attempt weight including the L2 selection multiplier. Let Z be the integral against u of the upper image sum after replacements less the original center $B=19190611/32000000$. Keep the coefficient of v and the constant charge separate. For $w_0=.003982$ the [calculation](budget.py) proves $Z\le av+bw_0$ with the following upward-rounded entries.

| Early rank | a | b | Line | Image scale | Response scale |
|---|---:|---:|---:|---:|---:|
| At least 2,048 | .402026625 | .039704832 | 5 | .765 | .785 |
| At least 1,024 | .485502564 | .039234160 | 6 | .765 | .785 |
| Any | .643616513 | .039234160 | 7 | .755 | .850 |

The last two estimates only need $v>.004$, since otherwise the probability bounds there follow from the retained mass directly. The first estimate applies at **every** v. For a nonnegative threshold t and a group with uniform hinge cost f keep $tv+1.000421\,\rho_{1280} f$, using [the independent digit calculation](../eightrows/excess.md#whole-groups-and-split-images). Split groups first use the convex comparison on the two halves.

* Use the [23 whole groups](../fullgroups/README.md#cost-on-the-retained-histories) of ten and their additional partners as above. Include the four [joint response tests](response.md) of ten. These account for 270 original scores.
* In block 14 use [the nine-target comparison](../fullgroups/opening.md) and the [individual projection price](../partials/price.md) on the remaining one. In the latter, the weight threshold contributes to a and the two mean bounds to b.
* For $d\ge2048$ use one [ten-target half comparison](../partials/exposure.md#positive-d) for block 15. For the second and third rows use the complete upper charges .088393189 and .246507138 at $v>.004$ [already proved](../partials/README.md#cost-and-verification). These include all block 15 omissions and extra partners. They apply uniformly over their earlier-rank alternatives by the common upper bounds in [the price estimate](../partials/price.md).
* In block 29 the [six images on high addresses](high.md) have a single whole comparison by the 31-bit count. The four other images were removed above.
* Reserve $4\cdot10^{-9}w_0$ for all added hinge exceptions. The [whole-block check](../fullgroups/address_cost.py) and the [partial-opening check](../partials/opening_cases.py) each need at most $10^{-9}w_0$ using the bound 1,000 on actual hinges including the two extra copies. The six high targets cost less than $1000\cdot2^{-1759}$. Ordinary losses in the moment or projection estimates remain included there.

Let $Q,s$ be the line intercept and slope in [the log](budget.log). Using the [all-active response mean](../activity/README.md), the inequality on the actual reached law is
$$
 Qv-s(Bv+Z)\le (200/199)\cdot .000919375 .
$$
For all three lines $Q>s(B+a)$. The original probability is at most
$$
 .000017923467+
 \frac{(200/199)\cdot .000919375+s b w_0}{Q-s(B+a)}
$$
in the cases where the price estimate is needed. The first term rounds up the earlier designated-plane, activity, image and point exclusions, including the full original reserve in [the two-mean proof](../eightrows/means.md#how-much-mass-would-require-a-proof). Every comparison on an individual block uses nonnegative tests on its own observation fibers.

## Scope of verification

[BitFiber](../pool/modules/BitFiber.lean) checks the dimension and counting steps under their hypotheses. [JointScore.split and integrate](../pool/modules/JointScore.lean) check the weighted polynomial comparison and the line integration. Its `large`, `middle` and `general` check the numerical implications given the respective image and response inequalities. The probabilistic identification of the physical entries, the Fourier moment estimates and their application to these hypotheses are written proofs with exact numerical checks. Run `bash pooledcost/check.sh --kernel` from the research directory.
