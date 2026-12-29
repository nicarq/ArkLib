# The L2 output needed for L3

Fix any [stock request and ordinary point](../Challenge.lean) before the common setup. This is a sufficient test for the `third` field with no hypothesis on native rank. [The critical point analysis](critical.md) removes the separate capped estimate below. **One tail estimate is still open** on the response Z₂ and matrix images T₂. The tests are for the proof only. [The current sufficient score](open8.md) adds a check using the pre-opening witness and preserves the 0.967 allowance.

## Two different laws

Write Xᵢ for the witness entering Lᵢ and pᵢ for its one-attempt admission probability. A reached expectation charges zero after an earlier failure. A fresh expectation uses exactly one original attempt at each of L0, L1, L2 and also charges zero if any attempt fails. Both laws have the same input, query, single setup and independent point draws. Neither expectation divides by a success probability.

In [OutputLaw.lean](../OutputLaw.lean), `outputMean_step` expresses each transition of the reached law as the corresponding fresh transition multiplied by ∑_{j<4096}(1−pᵢ)ʲ at the current witness. The multiplier accounts for first success and exhaustion. By the [early bounds](../early.md), `third_output` gives

    0.992 E_reached G(U,points,X₃) ≤ E_fresh G(U,points,X₃)

for every nonnegative G. Use `fresh_integral` for the explicit nested average. This step uses no statement about the distribution of the elements of X₂ or X₃.

Take a predicate P of X₃. Suppose the reached mass of P and p₃<1/40 is at most 2⁻¹⁴³. Then `third_of_fresh_output` shows that fresh mass at most 0.98425·2⁻¹³⁶ outside P suffices. One can instead use the reached law through L1 and one fresh L2 attempt with allowance 0.9875·2⁻¹³⁶ by `last_draw_test`.

## One test on the actual X₃

Use the union P of four tests. Each one passes when its score is at most 39/40.

* S₀ uses [the unconditional column table](../l3/review.md), without any subtracted cells. Round the energy up to a multiple of 50. Cap the table at the final price of 512 and average the 512 column prices. Charge each binary cell at 224 here and below. S₀ bounds 1−p₃ pointwise.
* S₉₀ and S₁₂₆ are the two fixed scores in [spectralbill](spectralbill.md).
* S₁₅₀ takes the **largest** 150-image score over all choices of three bands in each of rows 0–5,10,11. This includes the valid choice made in the proof of spectralbill. A passing minimum would be insufficient without proving validity of the minimizing choice.

The covered bound of 2⁻¹⁴³ is the written estimate from spectralbill, including the two fixed tests. S₀ adds zero mass below the admission floor. The maximum incurs no new union charge. One can drop any tests, retaining the same upper bound. This is an estimate for the original reached law.

[bandrange.py](bandrange.py) keeps the counts already selected in each row. At a tile z it considers all subsets of candidates whose product index is z modulo 64. All eight prices in that tile then depend on that subset alone. Accumulate extrema and prune counts that cannot end at three. The final state represents exactly 120⁸ possibilities. The checker also compares an additive example against sorting and recomputes ten assignments by summing the packed layout directly.

## A rank test with a prior probability bound at every input

[EndpointLaw.lean](../EndpointLaw.lean) defines `beforeOpening` by stopping the fresh experiment after the third successful mask but before evaluating the opening from X₂. The mask tests at this step depend only on X₂ and the L2 attempt. `conditional_endpoint` replaces the point in slot one of the tape of five fresh points by an independent draw and averages the resulting test. T₂ and Z₂ are fixed in this inner average. Only ten of the 26 coordinates of that draw enter the multilinear evaluation.

Consider raw rows 16 through 28 inclusive of X₂. Fix a block g as in [star](star.md), with g from 0 through 7. Before packing, take the 16 indices

    4g + {0,32,64,96} + {0,1,2,3}.

These supply four K lanes. After evaluation and expansion into physical words the block has 16 positions congruent to g modulo eight. They all receive weight w_g=1 for g=0,4 and 2 otherwise when decomposed for X₃. The weights sum to 14 over blocks.

Divide each row into aligned 64-cell faces by fixing the top four column bits. On each face the 1,024 scalar digits feeding one block come from **exactly 128 distinct words of one T₁ product** of index below 109. Indeed with column j and v=1024r+j−15808, the source word for offset i is

    256⌊v/16⌋ + 128(v mod 2) + i,

and its digit index is ⌊(v mod 16)/2⌋. [rawface.py](rawface.py) verifies the address counts and the product boundaries.

Call a prefix irregular if a nonzero row among those 13 has a block with no nonzero four-axis Jacobian minor polynomial. In a nonzero row some face belongs to a product other than the structurally zero sources of [marginal](marginal.md). Take the union over **all** such faces before inspecting their values. For one face and block, outside the earlier exceptional leaves the 128 words are uniform on that product's own comparison leaf. Extend to independent digit letters at cost η¹²⁸, η=2³²/q with q=2³²−99. No simultaneous comparison of different faces or products is required.

Use the eight disjoint six-axis stars of star, centered at 0,7,25,30,42,45,51,52. At each center the derivative columns are the six neighbor differences up to signs. With the center fixed, any step required to stay in a proper K-linear subspace forces at least one whole K lane, costing at most 16⁻⁴. Failure to reach rank four forces three or more such steps. All eight stars failing costs at most (64·16⁻¹²)⁸ on the grid. A full rank star exhibits the required polynomial by evaluation at its vertex. The irregular mass is bounded by

    2⁻³²⁰ + 13·8·16·η¹²⁸ (64·16⁻¹²)⁸ < 2⁻³¹⁹.

This is a bound before L1 and L2 selection. The raw cells are determined by the setup and root proposal, so the two fresh success indicators can be dropped here. A zero row has zero opening. The earlier [star proof](star.md) used a lift for the later rows. This argument needs only the separate 128-word estimates and covers the entire indicated interval without that lift.

## Removing the L2 opening values

On a regular prefix choose one nonzero minor per block of every nonzero row under consideration before drawing the point. The event that any chosen minor vanishes has probability at most 13·8·36/q⁴ < 2⁻¹¹⁶. This is the critical event. The restriction to noncritical points has each individual block dominated by 24 times uniform K⁴, by [the interpolation bound](star.md). Extend the 16 scalar words to independent digits at cost η¹⁶. These are restrictions of a probability measure, with no division by the mass of the noncritical set.

Write Oₐ for the packed energy of opening plane a of one such row. For each nonempty subset J of its eight planes, bound ∑_{a∈J} Oₐ by the entry at |J| of the following list.

| Planes | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Bound | 14,336 | 28,672 | 41,958 | 52,444 | 61,922 | 70,784 | 79,226 | 87,346 |

In fact each sum is the convex combination with weights w_g/14 of 14 times the unweighted sum of digit squares in the corresponding block over J. Any violation forces a block violation. The convolution in rawface.py uses 16|J| independent digits in [−8,7] on a single block, with upper tail at most 2⁻¹⁶⁷. All violations **outside** the critical set together cost at most 13·8·255·24η¹⁶·2⁻¹⁶⁷ < 2⁻¹⁴⁶. Dependence among rows, blocks and choices of J is allowed.

## Two scores before the point and one remaining tail

[outputtest.py](outputtest.py) uses S₀, S₉₀ and S₁₂₆. It first evaluates the score with every opening cell charged at M=14,336. Take the minimum of the three scores, called C. For the ordinary score A, improve each test on the 13 rows using the table. All other opening cells retain the cap M.

In one eight-plane tile let Fₐ(x) be the individual price with opening energy x, including upward rounding and holding the residual vₐ apart from the opening fixed. The fees outside the sum stay fixed. Choose slopes dₐ=Fₐ(M)−Fₐ(0)≥0 and intercepts

    bₐ = max_{0≤x≤M, x integral} (M Fₐ(x) − dₐ x).

It suffices to examine zero and the first integer of each new rounding interval. Sort slopes in decreasing order d₁,…,d₈ and let Bᵢ be the table, with B₀=0. Summation by parts gives

    M ∑ₐ Fₐ(Oₐ) ≤ ∑ₐ bₐ + ∑ᵢ dᵢ (Bᵢ−Bᵢ₋₁).

Indeed each partial sum in that order is bounded by Bᵢ. Take the smaller of this and the all-cap estimate per tile, then the minimum over tests. This gives A≤C. A passing C implies P at every point. A passing A implies P on regular prefixes off the two exceptional point events.

Thus `OpeningTests.price` bounds the fresh mass missing P by

    2⁻³¹⁹ + Pr_fresh[A>39/40] + 2⁻¹¹⁶ Pr_fresh[C>39/40] + 2⁻¹⁴⁶.

[third_before_opening](../EndpointLaw.lean) accepts the sufficient bounds 0.85·2⁻¹³⁶ and 2⁻²³ on the two displayed probabilities. The first can also use the proposed 2⁻¹³⁷. The theorem is conditional on the covered estimate and its explicit opening hypotheses. The probability reduction is checked in Lean. The spectral, packing, Jacobian and numerical arguments here have written proofs and arithmetic checks.

For the sharper reduction, let a prefix pass if A≤39/40 or **every** allowed pattern of [sorttile](sorttile.md) gives A′≤39/40. This is a predicate on `BeforeOpening` alone, computed entirely from Z₂ and T₂. One valid pattern with its subset guarantees suffices to infer P given the opening bounds. Its absence costs at most 2⁻¹⁵⁰. The [opening estimate](critical.md) costs at most 2⁻¹⁴², counting critical points. Both are joint masses in the fresh experiment.

In this version [third_of_prepoint](../EndpointLaw.lean) accepts

    Pr_fresh[three successes, A>39/40 and some pattern has A′>39/40]
        ≤ 0.967·2⁻¹³⁶.

If the guaranteed pattern is selected using extra observations, one can instead include the subset guarantees in the existential predicate on the prefix. The rank selection witnesses it when the selected score passes and those guarantees hold. Pay the image exception once in the prior mass in that version, using the spare 2⁻¹⁵⁰ in the arithmetic. The same reductions are valid using only A. The estimate on the ordinary score remains open.

## Diagnostics and limits

Give each stock runs directory from [the layout diagnostic](scorewide.md) as an argument to both scripts. Each 70-record directory has 63 distinct packed inputs by SHA-256. The following are joint maxima over both directories and the two single-record native replays, rounded up.

| Test | Actual openings | Ordinary estimate | All openings at M |
|---|---:|---:|---:|
| S₀ | .170995 | .638348 | .675288 |
| S₉₀ | .373044 | .780423 | .800292 |
| S₁₂₆ | .482310 | .879820 | .898346 |
| S₁₅₀ maximum | .543137 | | |

The tests charge the binary cap even in the first column. Repeated runs and chosen inputs do not establish the remaining tail. The reduction is valid even when the raw products are redundant or the setup prefix is determined by the native measurements.

## What can be propagated

`propagate` in OutputLaw applies at every h from 0 through 5. Let I and J be predicates on the setup, point draws and current witness, with pₕ≥a>0 on reached I. Then

    Pr[reach h+1, ¬J] ≤ Pr[reach h, ¬I]
        + Pr[reach h, I, one fresh attempt passes and produces ¬J] / a.

Only the new transition cost is divided by a. No independence from the setup or resampling of earlier witnesses is implicit. The rule allows different predicates at successive levels. To use it through L6 one still needs a regular set implying the appropriate floor or integrated retry bound and a bound on the fresh transition out of that set at each stage. The L3 score addresses coefficient overflow. The L4 and L5 response norm and the terminal encoding impose different obligations in [the ledger](../unrestricted.md). The L3 score alone gives no bound on their joint energies.
