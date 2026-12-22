# What the component estimates leave undetermined

A separate finite comparison law gives an obstruction. Its fee is at least **.001770984** even with three independent middle groups. With just one common middle group the fee is at least **.170609563**. Both exceed the shared sufficient allowance .000100309. This result concerns only the comparison below. It gives no probability estimate for the honest sampler and supplies no feasible history or counterexample to its completeness.

Use a unit-mass distribution of prefixes and the actual numerical tariffs, centering, pooled W, credit, cap and multiplier in the definition of D. In this paragraph the retained constraints are the final unconditional-in-input four-position middle hinge table applied at each prefix, the low moment and hinge bounds in [the low comparison](low.md), and the nonnegative upper prices on the other components. There are no constraints on the joint arrangement of middle components within a group. In particular, the comparison omits the shared mask equations defining low, middle and high simultaneously, layout-dependent middle input budgets, the earlier address and activation laws, and actual rejection conditioning. Setting every pass flag to true and all high, opening and bit energies to zero is a choice in this relaxation only.

## Exact marginals

Choose any fixed assignment of whole, split and residual positions respecting [collective/mixture.py](../../collective/mixture.py), with no zero branches or merges. Supply all 2,400 image planes with independent reference digits, each uniform from −8 to 7. Each plane has 32 weights one and 96 weights two for squared energy. At the raw proposal supply each of 1,024 low channels with fresh independent digits of the same law, all independent of images and the prospective middle events.

Each low energy has mean 4816, second moment about that mean 157352, and satisfies the marked constraints with zero error. Its mean is below all ordinary-side mean ceilings. Take N=64, J=32 as deterministic auxiliary counts, yielding zero for T and C(x). These meet the final moment bounds. The low hinges are checked on the 17 raw fine knots and the 17 sector knots for those counts by integer convolution. The eight opposite-side comparison knots already hold with its extra fraction zero. All these constraints concern the final scalar estimates only.

Partition the 512 physical columns into three fixed nonempty groups, or take just one group. Each group has an independent Bernoulli variable with probability 177/1000. On its hit set the middle energy of every side there to 10316, else zero. Thus the doubled-side and pair energies both take values 20632 or zero. The grid count checks that 10316 belongs to the support of a single digit-plane energy. For every hinge in the final unrestricted middle table check

    (177/1000) (20632 − 896 i)₊ ≤ b_i / 10^6.

Here b is the last row of [carried/bands.json](../carried/bands.json), followed by the exact endpoint zero. The largest admissible probability at that pair of values is 9992017/56375000. This checks the raw hinge constraints, before convex interpolation or rounding of event profiles.

## Centered image sum

Let x denote x_D from the actual centered prices for this synthetic grid. For whole positions use the price on each plane, for split ones the mean of the prices on twice each half energy, for residual ones the quartic in [collective/mixture.py](../../collective/mixture.py). Subtract the respective rounded means, sum, then multiply by α/g. The weighted energy of a half uses 16 weights one and 48 weights two. The two sets of means and the quartic means match collective/mixture.log by exact convolution. The maximal assigned sum of rounded means plus one per split plane is 509958448392 over the block assignments, at most M. The rounded-half inequality of halfrows/README.md and quartic domination therefore give V ≤ M+g x/α. This also follows for the pooled W since it never exceeds the sum of individual image prices.

Each centered plane has mean in [−1,0]. Its second moment is at most 31262823838041995, including the averaged halves by convexity. The 2,400 plane values are independent. Thus E x ≤ 0 and

    E x² ≤ (α/g)² (2400 · 31262823838041995 + 2400²) ≤ .000636360.

This uses the actual signed centered sum on the synthetic images. No replacement by the smaller pooled deviation is made.

## A lower estimate on the common hit

Let p be the chance that all groups hit. For three groups p=.005545233. Conditional on this event each column has energy at most 7·14336+20632, within the table. Every 50-step tariff value obeys

    level[i] ≥ 170000 · 50 i − 7971776792.

Thus the bill is bounded below by the sum of those affine functions of the true energies, since the levels use upward rounding. Write Z for this affine sum minus S. It uses 3,424 independent energies and the 512 deterministic middle contributions. Its mean is 5556842496 and variance 170000²·3424·157352. Hence E(−Z)₊ ≤ Var(Z)/(4 E Z) ≤ 700512336 by the square inequality pointwise. The event is independent of images and lows.

Set A = pg−β₀M and B = g(p+β₀/α), so 0<A<B. At any enabled prefix the conditional proposal mean minus the credit is bounded below by

    p (S−αV) − β₀ V − r ≥ A − Bx − r,

where r = p E[(−Z)₊ | images, all groups hit]. This uses only the all-hit event and gives zero credit for the contribution to the proposal mean on other events. If the prefix is disabled, V ≤ M+gx/α forces x ≥ .99 and the multiplier vanishes.

[MiddleComparison.factor](../pool/modules/MiddleComparison.lean) checks the global inequality

    m(x)(A−Bx) ≥ A − (B−A)x − 5Bx².

For x ≤ .8 use 1/(1−x) ≤ 5 for the quadratic remainder. In the middle branch the difference is (4−x)A+(5x−4)xB. At x ≥ .99 the right side is nonpositive. [MiddleComparison.lower](../pool/modules/MiddleComparison.lean) uses the conditional lower bound at enabled prefixes with the earlier RawCost.mult_limits. Disabled prefixes satisfy the same conclusion from the factor inequality directly. Integrating and using the sign of E x gives

    E D ≥ (γ/g) [ A − 5 B · .000636360 − 5 p · 700512336 ].

Run [obstruction.py](obstruction.py) in [the replay](README.md#replay) for the [exact checks](obstruction.log). The quoted decimal lower bounds use the unrounded rational second-moment and shortfall bounds in [obstruction.py](obstruction.py). This example separates a limitation of the unrestricted component comparison from the missing honest joint-law estimate. To meet the diagnostic one needs more information than those marginal inequalities even on the independent reference digit grid.
