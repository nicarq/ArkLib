# The original expected response cost

For every admitted table and ordinary query fixed before the
[shared ideal setup](../historymass/README.md#experiment), the
[joint column calculation](columns.md) gives
$\mathbb E[1_{R_2}D]\le 12.328955858$ under the existing local image
comparisons. It imposes no rank, activity, period or support test on
the request. This is a loose bound on a charge that can exceed one.
The [L3 diagnostic](../residualrank/response.md#integrating-the-test)
leaves **0.000100309** for the response and two image terms together.
That target remains open.

[Averaging whole proposals at one prefix](averages.md) gives a
decreasing sequence of upper bounds for this same expectation.
The approximation error is at most $0.154866522/\sqrt{k}$ for
$k$ copies. The finite averages still require integration over the
original reached law.

The [raw mask test](../fourword/residual/README.md) bounds the same
charge in billionths by $2.525+20799\,\mathbb E_{\rm raw}(T-1480)_+$.
[Transfer.trajectory](pool/modules/RawTransfer.lean) proves the
integration given the physical mean comparison, earlier selection
and exceptional mass. The remaining raw mean is unknown.

The [four-word comparison](../fourword/README.md) gives a different
way to bound the same expectation. It removes the common fresh
opening point from the remaining integral over masks. The
[73,231-byte plan](../refs/schedule-catalog.tsv#L94), cap, witness
and retry rules remain unchanged.

## What the physical bounds use

| Upper bound | Quantity | Additional information used |
|---:|---|---|
| 12.374771870 | Each prefix | The four physical tariff floors |
| 12.371612136 | Each prefix | [The centered price and the allowance use the same cells](centered.md) |
| 12.362585656 | Reached expectation | The prescribed eight [split-image comparisons](../halfrows/halves.md) |
| 12.355084543 | Reached expectation | [The activation and expected shortfall of whole groups](activation.md) |
| 12.349861986 | Reached expectation | [Root support and free setup entries in block 15](support.md) |
| 12.328955858 | Reached expectation | [Joint prices for selected cells in each physical column](columns.md) |

The expectation uses the original reached mass, without dividing by
the chance of reaching L2. The last four lines require the prior local
designation and observation rules. They do not permit selecting the
split images after observing their prices. [Exact arithmetic](slope.log)
checks the finite grids. [PhysicalCap.scaled](pool/modules/PhysicalCap.lean)
proves the multiplier inequality given an affine bound on the centered
price. The assignment, probability and sampler arguments are written.

## A sharp variance inequality

At a reached prefix take the original conditional law of one raw
proposal. Write $Y$ for the capped pooled price on an enabled pass
and zero otherwise. Put $a=3V/5$, $b=37V/25000$, and
$r=\gamma m(x_D)/g$ with the [original multiplier](law.md).
For any nonnegative comparison $Z$ on the **same outcome** with
$\mu=\mathbb E Z<a$,
$$
 D \le r\left(\mathbb E(Y-Z)_+
       +0.225199389\,\frac{\operatorname{Var}(Z)}{a-\mu}\right).
$$
The allowance and the credit are each applied once. The expectation
and variance retain correlations between all columns. Use $Z=Y$
when its mean is below the allowance or a less expensive comparison
when it is not. The inequality integrates over all reached prefixes
with separate choices of $Z$.

[Referee.threshold](pool/modules/Threshold.lean) proves the constant
is the smallest multiple of $10^{-9}$ for the
[locked family of laws](Statement.lean). This improves the
[quarter-variance coefficient](pool/modules/Baseline.lean) by
9.92%. The number 0.225199389 is a coefficient. It has no interpretation
as a failure probability.

To see the gain, put $x=Z-\mu$, $d=a-\mu$, $c=b/a=37/15000$ and
$t=0.225199389$. The [upper proof](pool/modules/ClimbTarget.lean)
chooses $L$ so that on $x\ge-\mu$,
$$
 d(x-d)_+\le t x^2+Lx+c(\mu+d)d .
$$
For $0<\mu\le0.097a$ take $L=t\mu+cad/\mu$. The
[discriminant calculation](pool/modules/ClimbDiscriminant.lean)
handles the positive branch. For $\mu\ge0.097a$ take
$L=(1/2-2t)d$ and complete squares on both sides of the kink.
The proof treats zero mean separately. Averaging cancels $Lx$,
and the credit cancels the constant term after dividing by $d$.
[CenteredMajorant](pool/modules/CenteredMajorant.lean) carries this
through the raw mean, positive part and reach weights.

For the [isolated lower witness](pool/modules/Standalone.lean), one
prefix of unit mass has two outcomes. With probability $14/297$ take
$Y=13265443844$ and $Z=1794119046336/193$. Otherwise both vanish.
Use $V=7726610880$ and $x_D=0$. Substitution requires a coefficient
in billionths at least $7423882744700000/32965821$, strictly between
225199388 and 225199389. The [replay](replay.py) checks the same
aggregate prices on the supplied tariff with zero image energy
and a high bill at energy 72576. These synthetic masses and prices
have no established realization by the honest sampler. The analogous
[sharp ceiling](pool/modules/Endpoint.lean) also belongs to the
abstract price model, where $x_D$ is free.

## Direct test for a target cost

Let $\bar y=\mathbb E Y$ and $v=\operatorname{Var}(Y)$. For any
$u\ge0$, $b>0$, if
$$
 \bar y\le a+b+u,\qquad
 v\le4(b+u)(a+b+u-\bar y),
$$
then [SquareCharge.target](pool/modules/ConditionalCredit.lean) gives
$D\le ru$. At $u=0$ the variance inequality alone implies $D=0$.
This test allows $\bar y\ge a$ and uses no independence assumption.
It follows by averaging $4l(Y-a)_+\le(Y-a+l)^2$ at
$l=a-\bar y+2(b+u)>0$.

## Checks and limits

Run `bash check.sh --kernel` from this directory with the existing
ArkLib toolchain and `axiomsweep` binary. The [shared judge](../leanpool/README.md)
checks the statement hash, imports, exact theorem types, axiom
closures, source-built index and aggregate replay.

* [Three independently generated prefixes](samples.log) each have four
  prospective proposals. These use the [corrected reference](../reference/model.py#L42)
  and the [full 192 binary cells](../reference/profiles.cpp#L164).
  The [Lean execution](Replay.lean) and independent price calculation
  agree on 38,400 column values across 15 cases, including stops, a
  disabled prefix, the two multiplier cutoffs and an order-of-averaging
  control. [All three four-draw averages](replay.log) gave zero excess.
  The centered-price replay uses a fixed illustrative assignment.
  These observations do not estimate the conditional law.
* [Falsification](falsify.py) tests the inequality on 3,275 grid laws
  and 4,000 further weighted laws. The Lean proofs establish the
  inequalities for all finite rational laws satisfying the stated
  hypotheses. The definition of `priced` accepts the tariff and the
  centered sum as inputs. Applying the lemmas to the sampler requires
  the physical calculations above. Neither a fixed implementation seed
  nor the entire protocol is certified by the finite tests.
