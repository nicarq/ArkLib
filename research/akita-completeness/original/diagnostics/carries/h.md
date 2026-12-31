# Middle and high energy in a single physical column

For any fixed request, the reached probability that **any** of the
512 physical columns has at least 38000 packed energy in its two
middle and two high cells is below **.00082**. At 36000 it is
below .0142. This controls concentration in a few columns even if
the [overall high mean](b.md) stays low.

Write Xⱼ for the four-cell sum, with zero on stops. These bounds
on E (Xⱼ−c)₊ hold separately at each j, under the [original law](../../Challenge.lean).
The last two give the stated probabilities by multiplying by
512 and dividing by the gap to the threshold.

| c | Upper bound |
| ---: | ---: |
| 13440 | 3195 |
| 24640 | 916 |
| 30240 | 111 |
| 31360 | 15.14 |
| 32480 | 2.283 |
| 33600 | .269 |
| 34720 | .0353 |
| 35840 | .00344 |

The first three estimates use both middle and high moments.
The last five allow the middle contribution to reach its maximum
28672. The same prices bound the mean excess of the sum of the
largest k columns over kc after multiplying by 512. No rank
hypothesis, joint uniformity or column independence is needed.

## A smaller high moment from the earlier law

Take one raw column feeding a high cell, and the raw half-turn
pair Y,Z at any rotation on a fresh L2 attempt. Write B for the
summed energy of its 30 packed X₂ input cells. Set everything
to zero if L2 was never reached. For s,t ≥ 0 with s+t positive,

    E[cosh(sY) cosh(tZ) | X₂] ≤ exp(aB)
    a = (s²+t²) min(.13125, .246 (cosh(u)−1)/u²),    u = 16(s+t).

Indeed the two tap vectors are orthogonal with squared norm B
by the [half-turn identity](../routes/e.md). The linear combinations
for sY ± tZ have entries bounded by u. Use [the colex transform](../../l3/shape.md#the-truncated-support)
and either the quadratic proxy or the product bound with
cosh(v)−1 ≤ v²(cosh(u)−1)/u². Both estimates hold before selection.

By [the layout](../../StockFold.lean), every raw column has at
least 13 cells among T₁[0] through T₁[108], and four L1 high
cells. Take 13 of the former, and pay 14336 for each of the
13 remaining inputs. Cauchy between the two collections and
Jensen within each give

    E exp(aB) ≤ exp(13·14336a) √(G H).

Here G bounds E exp(26aV) for one chosen T₁ cell of energy V.
Use the [128-word marginal](../../universal/marginal.md). Set

    g(w) = Σ_{i=−8}⁷ exp(26awi²)/16
    G = (2³²/4294967197)¹²⁸ g(1)³² g(2)⁹⁶ + 2⁻³²⁰ exp(26a·14336).

On good leaves, extend the field words to the full digit grid.
Each digit uses a distinct word. A zero cell, including one
zeroed on a stop, only lowers the price. This comparison does
not reveal any other setup product.

For H bound E exp(8aV) at any L1 high cell. Jensen with weights
wᵢ/224 within that cell reduces to exp(c h²) at a single
high magnitude h, with c = 8·224a. Conditional on supports the
fresh L1 raw letter has 110·31 independent signed terms bounded
by four, hence variance proxy 54560 by cosh(x) ≤ exp(x²/2).
The two carry thresholds give

    pᵣ = min(1, Σ_{b∈{136,119}} exp(−(256r−b)²/(2·54560)) / (1−1.5·10⁻⁹))
    H = 1 + Σ_{r=1}⁸ pᵣ (exp(cr²)−exp(c(r−1)²)).

Apply the [first-passing correction](../../EarlyAdmission.lean)
to the tails alone. This establishes the bound including earlier
stops, so subtracting one from the cosh product and its full
expectation bound is valid.

## Pricing the sum

Use [the joint sign reversal](joint.md) with the same choice of
two half-turn pairs and the actual [scattered addresses](../../columns.md).
For the middle pair y,z and high pair Y,Z, put

    W = M(y)+M(z)+h(Y)²+h(Z)²
    M(y) = (floor((y+136)/16) mod 16 − 8)²
    h(Y) = min(8, |floor((Y+136)/256)|).

On passage the site and cell average of 224W equals Xⱼ.
Apply Jensen to (224W−c)₊, drop the pass indicator on this
nonnegative function and average with its sign reversal.

Run `python3 -I -B h.py`. The [checker](h.py) uses the eight
middle charges of [joint.py](joint.py) and its high cosh charges
with denominator exp(13·14336a) √(G H) − 1. Each high charge
costs at most one by the preceding argument. It checks a pointwise
majorant for the reversed average of (W−c/224)₊ over all middle
residues and high breakpoints, in billionths, with s,t in units
of .0001. The reported integers include the factor 224 and
division by 1−.0047198061 for [L2 selection](../../OutputLaw.lean).
The arithmetic uses [outward intervals](../../l3/certificate.py).
The local arXiv search included [scalar signed-sum bounds](https://arxiv.org/abs/1307.3451).
Neither literature search supplied the joint carry estimate.

The two rare-event prices apply to [exhaustion](../../Challenge.lean)
and the [cap-40 bill](../../RetainedBudget.lean) on those events
by their unit bounds. Smaller columns can still combine with the
low plane and suffix to overflow. The unrestricted L3 estimate
remains open.
