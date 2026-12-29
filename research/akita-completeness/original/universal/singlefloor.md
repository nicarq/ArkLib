# Why a single expensive column cannot carry the L3 charge

There is an admissible fixed request for which each j in {6,9,30} satisfies

    Pr_fresh[S and Vⱼ > 72000] > 2⁻⁹⁹.

This is a **marginal** assertion for each of the three columns. It gives
no bound on the chance that all three exceed 72000 together. It disproves
the maximum premise of [TwoTail](../TwoTailLaw.lean) on its own. The
[earlier triple construction](thirdfloor.md) separately disproves the
third-exceedance premise. Neither is an exhaustion event.

## A lower bound under the original law

Use [block 315 with zero query](productfloor.md), its events E and G and
the fifteen unused tape slots. E has probability above .925 · 2⁻⁵² and G
keeps at least .995 of it. Both events together imply the three fresh
passes S. The request is on the active branch for every root proposal
because 315 < 1013 and block 315 is nonzero. The low cells also imply
X₂ is nonzero.

For the chosen j put Y = 28672 + Mⱼ + Oⱼ. Then Y ≤ 71680 and
E[Y | E,G] ≥ 28672 + 8280 + 4815 ≥ 41760. The conditional mean averages over the original setup and the prospective
draws on E,G. The elementary bound

    Y ≤ 41696 + 29984 · 1{Y>41696}

gives Pr[Y>41696 | E,G] ≥ 64/29984. On each such history, refilling
the fifteen slots preserves E,G,Y. Its five selected image planes have
total T₅ dominating the independent digit grid at factor .999 on
nonnegative tests. In the notation of [the polynomial count](productfloor.md#exact-lower-bound-after-clipping),

    2³⁸ ∑_{30304 ≤ t < 30720} [zᵗ] A(z)¹⁶⁰ B(z)⁴⁸⁰ > 16⁶⁴⁰.

These bins alone ensure Vⱼ ≥ Y+T₅ > 72000. The fresh probability is
strictly above

    .919 · 2⁻⁵² · (64/29984) · 2⁻³⁸ > 2⁻⁹⁹.

The first proposal in each nonce table suffices to realize this event.
The same lower bound holds for the reached witness. No fresh setup
is substituted between levels. The full term retained at L2 is the true
first pass, including its dependence on the setup.

For any nonnegative estimate C that charges at least c on this event,
E_fresh[1_S C] > c · 2⁻⁹⁹ when c>0. Thus the [retained budget](../RetainedBudget.lean)
allows a uniform charge there of at most 2.5792 · 2⁻³⁷ < 2⁻³⁵.
A large column has to be assessed together with the rest of the output.
In particular a proof that simply removes all these histories overspends
even the entire 2⁻¹²⁸ target.

## Which sufficient conditions fail

* [Threshold.third_of_six](../ThresholdLaw.lean) uses an abstract reading.
  For the proposed [physical reading](sixlimits.md), field `h₁₀₁` fails.
  Both type-10 cutoffs are below 72000. Field `h₁₀₃` fails independently
  by block 1022 since both third cutoffs are below 59900. This conclusion
  does not cover tests restricted to a smaller residual event unless the
  removed mass is accounted for.
* In every one of the eleven [weighted choices](orderprice.md) take
  i=1441, t=50i−49=72001. The checker returns (k,r)=(1,0) for the
  type-10 group. The coefficient of the count is 1 and the price jump
  is 57242317 in billionths.
* The two [active estimates](threeactive.md) also select (1,0) at i.
  The refined table jump is 73481072. In the structural case the
  corresponding energy threshold is only 69201. The jump on the
  refined table does not use the cap on the separate correction.

In the last two cases H ≥ 57242317/(512·10⁹) > 2⁻¹⁴ on the event.
Its expectation exceeds 2⁻¹¹³. This also rules out clipping H at one
and choosing among these rows after seeing the witness.

## The degree-40 moment

The local polynomial term in [joint40](joint40.md) fails even after
clipping at one and for any proposed centers cⱼ ≤ 49184. On E,G let
v be Vⱼ. Its conditional mean is at least 28672 + 8280 + 6·4815 ≥ 65800.
The five image means use the individual uniform projections and the
lower digit counts from [the joint test](productfloor.md#the-capped-joint-estimate-fails-as-well).
In particular no independence of the six contributions is needed here.

For the type-10 degree-20 polynomial P put z₀ = 2(65800−49184),
a = P(z₀), b = 4P′(z₀) and D = P(2(100000−49184)). All Taylor
coefficients of P at 2(65000−49184) are positive. The checker gives

    0 < a < 800 b,    a²/D² > 2⁻⁶⁹,
    a(a + b(12·14336−65800)) ≤ D².

For v ≥ 65000 the square P(2(v−49184))² is nondecreasing and convex.
Reducing the center can only increase that square. The tangent
a(a + b(v−65800)) bounds it below and is nonpositive for v ≤ 65000.
The last displayed inequality puts the tangent below the clipping
threshold on the whole physical range. Thus even the clipped local
contribution has conditional mean at least a²/D².

Multiplying by Pr[E,G] gives more than 2⁻¹²² against a proposed bound
below 2⁻¹³⁶. Restriction to passing proposals is legitimate for this
lower bound because the test is nonnegative on the larger domain.

## Checks and limits

Run `python3 -B universal/singlefloor.py` from the original directory
after the prerequisites of [productfloor](productfloor.md). It verifies
the integer coefficient sum, the two tables and the polynomial tangent.
[ProductFloorLaw.lean](../ProductFloorLaw.lean) proves the transfer to
the spike probability in `first_hit` assuming the event, mean and grid
bounds. Establishing those inputs in Lean remains open. All counterexamples
in this note concern the specified comparison tests. No hypothesis of
`Retained.Estimates` has been discharged.
