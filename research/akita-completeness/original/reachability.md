# What the L2 output has to guarantee

**The count of large columns was a proof obstruction.** On the original process a fixed rank-one input produces three exceedances with probability above 2⁻¹¹⁰. That is over 2²⁶ times the proposed tolerance. The [construction](universal/thirdfloor.md) rules out the two count tests, including the active variant. It gives no lower bound on admission shortfall or exhaustion. On [three concrete histories](diagnostics/physical.md) the count is three and the upper bounds on rejection are below .02911, .03882 and .0491. **Unrestricted L3 is open.** There is no evidence here that any protocol change is required.

Use [Retained.challenge_of_estimates](RetainedBudget.lean) as the single accounting argument. At L3 the statistical question is now whether

    firstThree f r (fun _ _ x => (1 − 40 · admission 3 x)₊) ≤ 2.5792 · 2⁻¹³⁶

for every fixed f and r. Here a₊ = max(0,a). The expression includes the three passing indicators. At L4–L6 estimates must use the distribution specified below. Bounding this L3 expectation **only** pays for L3 exhaustion and the loss in passing to that distribution. Nothing about the later response sizes follows from the L3 estimate alone.

The [block 315 proof](universal/productfloor.md) also rules out replacing
this expectation by any of eleven short-product bounds or FourDraw. Clipping
these prices at one still loses too much. Even choosing the smallest of all
twelve realized prices after seeing the output costs more than 7.2 · 2⁻¹³⁶.
The [capped joint estimate](universal/productfloor.md#the-capped-joint-estimate-fails-as-well) separately exceeds 2⁻⁶⁶ on this input. Even the maximum premise alone is false. [A specified column](universal/singlefloor.md) exceeds 72,000 with fresh probability above 2⁻⁹⁹. These are obstructions to sufficient estimates. None bounds the actual
failure probability from below.

## The actual finite experiment

* Fix f and r before drawing any coins. [Challenge.lean](Challenge.lean) uses the uniform product of one tape of 5,242,880 field words, five independent arrays of 26 extension words, and seven independent tables of 4096 proposals. Stage zero uses the ordinary query. Folds 1 through 5 use the five subsequent points. The proof may condition on the whole tape and all five points. It cannot refresh the tape at a later stage.
* [StockSampler.lean](StockSampler.lean) gives attempt sizes, truncated colex support, signs, the rounded projection filter starting at L4 and the level-specific tests. L3 draws twelve independent 129-bit words. Each gives a support from the first 2⁹⁸ ranks and 31 signs. All 65,536 coefficients must lie in [−528,495]. Later levels draw 172, 165 and 151 candidates per attempt, respectively. Insufficient accepted candidates count as failure. The L4–L6 norm caps and terminal Rice test are included in `trial`.
* Starting at `native f`, follow `reached`. Failure stops the process. The first passing proposal feeds [Stock.next](StockFold.lean). The latter uses the same tape for images, quotients and compression. At L2 the pieces have lengths 393216, 30720, 307200, 8192, 8192, 4096 and 4096. Packing stays within a cell. In [physical column j](columns.md) the three response planes use the pairs at 171j, 171(j−1), 171(j−2) modulo 512. A calculation co-locating the three planes is invalid.
* On an unreached path `score` is one, so `exhaustion` contributes zero. By [Seven.failure_eq](SevenLaw.lean) the probability of any response exhaustion on this request equals the sum of its seven unconditional stage costs, including exhaustion of the final table. No unrelated early stops occur in this experiment. [Stock.Challenge](Challenge.lean) requires a **single** vector of seven bounds for all requests whose sum is at most 2⁻¹²⁸. Equivalently one must bound the sum of the seven separate maxima over the finite set of requests. The maximizing requests may differ.

This concerns [Theorem 10.9](https://eprint.iacr.org/2026/1983.pdf#page=73) in the pinned coefficient model. It uses the existing 73,231-byte row. It makes no change to the prover, verifier, randomness, parameters or encoding and proves no new serialization or implementation equivalence claim.

## Work backward from each stage

Fix the request. Let μₙ be the subprobability law of the reached state (tape, points, Xₙ), and let p be the admission of Xₙ at that state. Put N=4096. For a continuation g, let Fₙg be the mean of g on the next state multiplied by a **single fresh** passing indicator. In particular Fₙ1=p. Define

    R(p)=(1−p)ᴺ,    W(p)=∑_{j=0}^{N−1}(1−p)ʲ,    Tₙg=W(p) Fₙg.

The probability of the first success occurring at index j contributes the factor (1−p)ʲ to the fresh passing measure. Thus Wp=1−R, including at p=0 where W=N. [Stock.first_paid and outputMean_step](OutputLaw.lean) give μₙ₊₁g=μₙTₙg for n<6. This identity does not assert uniformity of any setup projection conditional on a success.

For h=3,…,6 start with gₕ,ₕ=R(pₕ) and let gₙ,ₕ=Tₙgₙ₊₁,ₕ. By [Retained.mass_of_failure and backward_eq](LedgerLaw.lean), the h-th stage cost is **exactly** μ₃g₃,ₕ. The four integrals against the L2 output are necessary and sufficient for the four corresponding entries of a fixed budget. They are the weakest requirement in this sense. They also apply from μ₂ by prepending T₂. A scalar summary of admission alone cannot in general determine them. For example, at the same p the continuation can pay zero everywhere or one on every passing mask. These are extremal bounded tests, not claims that either describes a particular stock history.

## Three analyses of the same event

All three keep the same admission predicate, proposal order, setup and budget. None of the cutoffs used to prove a bound changes `trial`.

| Analysis | What it needs at L3 | What happens to L4–L6 |
|---|---|---|
| [Maximum and third exceedance](TwoTailLaw.lean) | Use the rotation estimate to bound admission outside a maximum or at least three large columns. Prove that union has very small fresh mass. | Discarding all histories below 1/40 justifies a factor 40 on the rest. The count budget is false even with the active restriction. Retire this route. |
| Direct expected exhaustion | Bound μ₃R. This needs neither a count nor a hard floor. | Exact T₃ is valid for every input. The general upper bound on its density relative to a single pass is 4096, a factor 102.4 above 40. Equality in W is at p=0, where the passing measure vanishes. One cannot keep the old later comparison free of charge. |
| Backward calculation with bounded density | Pay a continuous shortfall at L3. Keep the rest of the mass with its actual first-pass weights truncated only for the analysis. | The later comparison still gets 40. The lost mass bounds the error for *any* continuation valued in [0,1]. The new weighted estimates at L4–L6 must still be proved. |

For the direct calculation write M(t)=Pr[reach L3 and p<t]. On the finite probability space, expanding each atom by integration gives

    μ₃R = ∫₀¹ N(1−t)ᴺ⁻¹ M(t) dt.

For any 0=t₀<t₁<…<tₘ≤1, an upper sum is

    R(tₘ) μ₃1 + ∑_{i=1}^m (R(tᵢ₋₁)−R(tᵢ)) M(tᵢ).

For each atom the sum telescopes to the price at its lower grid endpoint. Equality holds on a grid including every score and 1. The same identity for the shortfall at L3 integrates 40M(t) from 0 to 1/40.

[Exact rational checks](diagnostics/retained.py) distinguish the requirements. Each exponent b means 2⁻⁽ᵇ⁺¹⁾ < R ≤ 2⁻ᵇ. Densities are rounded up.

| p | b | W at most | (1−40p)₊ |
|---:|---:|---:|---:|
| .005 | 29 | 200 | .8 |
| .010 | 59 | 100 | .6 |
| .020 | 119 | 50 | .2 |
| .023 | 137 | 43.478261 | .08 |
| .024 | 143 | 41.666667 | .04 |
| .0249 | 149 | 40.160643 | .004 |
| .025 | 149 | 40 | 0 |

For example put mass 2⁻¹³³ at .024 and the rest at 1. This abstract law violates the old 2⁻¹³⁶ floor budget but passes the new L3 test, even using the full .04 charge. Raising the mass to 2⁻¹²⁸ still gives tiny expected retries but exceeds the new loss budget. These examples prove logical separation for admission laws. They do not show how often such scores occur in Akita.

### Why the setup must remain in a first-moment calculation

The [shared setup example](diagnostics/shared.md) realizes all 300 L2
image products at fixed X₂. After fixing the tape, a bound on the shortfall
from the exact sum of marginal overflow probabilities can cost more than
2⁻¹⁷ even after averaging over the fresh L2 proposal. The conditional
obstruction holds with the original nonce rule. The expectation in the
third field retains the average over the tape, which is essential for a
proof using just these sums. Overlap between violations may also allow
a smaller upper bound on their union.

[The uniform-image example](diagnostics/dense.md) strengthens this
obstruction. Even averaging over a full-rank conditional image law
can leave a marginal charge above five times the entire budget. The
remaining options include averaging the cost over earlier observations
or bounding overlap before summing. [OverflowLaw](OverflowLaw.lean)
formalizes the latter comparison for a product split of the L3 mask.

## The common rule for all folds

Choose a nonnegative cap K before the current proposal table. It may depend on the request, stage, shared tape, points and current witness. The exact weight is split into

    kept weight = min(K,W),
    D(p,K) = (W−min(K,W))p = (1−R−Kp)₊,
    B(p,K) = R+D = max(R,1−Kp).

For any 0≤g≤1 the extra charge D suffices since 0≤Fₙg≤p. It is the least nonnegative charge permitting the factor K uniformly over all such g. Take g=1 to attain a positive charge. See [Retained.minimal, joint and conserved](RetainedLaw.lean). For K=0 this discards the state. K=4096 keeps every selected history. The cap is never used to decide whether the prover passes.

Build ν starting at μ₀ with transition min(K,W) Fₙ. For n≤6 and bounded test g as above, [Retained.lower and upper](LedgerLaw.lean) give

    νₙg ≤ μₙg ≤ νₙg + ∑_{i<n} νᵢDᵢ.

Apply this inequality to a **probability** of failure, before replacing it by any unbounded exponential estimate. A bounded loss cannot in general control the expectation of an unbounded statistic. [Retained.once](SurvivalLaw.lean) also gives a fixed-request bound on any exhaustion by ∑ᵢνᵢBᵢ, since the change in total retained mass at a stage is exactly νᵢBᵢ. Under the standard policy there is no terminal loss and this avoids charging earlier losses in multiple entries. A general cap at L6 can also charge an unnecessary terminal loss. The sum of seven uniform bounds uses [Retained.challenge](LedgerLaw.lean) and allows for earlier losses in each later entry.

[Retained.above](PolicyLaw.lean) proves B(p,K)≤(1−Kp)₊+R(1/K) for K≥1. At K=40 the last term is at most 2⁻¹⁴⁹. This treatment works on deterministic, structured and rank-deficient requests without change. It requires neither native surjectivity nor any upper bound on a column. It does **not** require the score alone to determine the next witness.

## The four remaining estimates

Take u=2⁻¹³⁶ and e=u/8192. Use K=4096 except at stage 3 where K=40 and at stage 4 where K=200 on a predicate A of the reached state and zero off A. One may take A everywhere. For a narrower A every excluded L4 history is paid at full cost in the L4 estimate. [Retained.Estimates](RetainedBudget.lean) asks for the following, with the same A across the latter three tests for each request.

| Field | Bound | Content still missing |
|---|---|---|
| third | fresh integral of (1−40p₃)₊ ≤2.5792u | A joint estimate on the actual L2 output including all setup correlations |
| fourth | ν₄B₄ ≤72.5u+e | L4 norm and mask cost, including any excluded states and the residual for density 200 |
| fifth | ν₅R₅ ≤8u | L5 exhaustion on the retained preceding transitions |
| terminal | ν₆R₆ ≤20u+e | Terminal norm and Rice encoding on those transitions |

[Stock.third_output](OutputLaw.lean) compares the fresh integral from three prospective passing indicators to .992 times the actual reached integral. It uses the proved early bounds, without replacing the law of successful masks by the unconditional law. Thus ν₃B₃≤2.6u+e by [Retained.third_bound](RetainedBudget.lean). Let c₃=2.6u+e and c₄=72.5u+e. The seven allowances are

    e, e, e, c₃, c₃+c₄, c₃+c₄+8u, c₃+c₄+20u+e.

The sum is (255.9+11/8192)u<2⁻¹²⁸. Theorem [Retained.challenge_of_estimates](RetainedBudget.lean) proves this implication against the unchanged target. The first three costs follow from [early_exceptional](EarlyStock.lean). **None of the four new expectations has been bounded for all inputs.**

### How much of the downstream work transfers

The numerical allocation allows the earlier L4 allowances of 8u for exclusions, 64u for rare states and .5u+e for retry on the rest. This decomposition is optional. The [old tier proof](TierBudget.lean) applied those tests to histories satisfying a hard L3 floor. The retained law may put positive weight below it. It may also keep 0<p₄<1/200 on A. Older L5 estimates restricted to the L4 floor need A to enforce that floor or a fresh proof on ν. Since A can depend on all points, a later argument using a fresh point must prove the needed independence or drop that restriction on the nonnegative integral first.

* The factor 40 in [retryfour](terminal/retryfour.md), [onetrace](terminal/onetrace.md), [unmarked](terminal/unmarked.md) and the [six-interval version of the L5 estimate](precursor/columns5.md) still bounds the selection step by positivity. The factor 200 at L4 works the same way. Separate assumptions on earlier observations and energy remain.
* The [four-marginal version for L5](precursor/separate4.md) and the [terminal comparisons](terminal/tail.md) do not rely on p₃≥1/40 in the same way. Any proven bound for a nonnegative cost on the entire original law restricts to ν. Restricting an equality in law requires its own justification. None of the rank or energy conditions in these comparisons may be assumed on the basis of K.
* In particular, if some fixed request already determines the reused tape prefix from earlier readings, declaring it exceptional cannot work uniformly. See the [prefix example](unrestricted.md). The calculation above retains those requests.

## Reproduction and limits of the evidence

Run the [Lean checker](check.py) and [arithmetic replay](replay.py) as in the [project instructions](README.md). The relevant replay sections are `third_floor`, `physical_traces`, `retry_samples` and `retained`.

* The [three-column lower bound](universal/thirdfloor.md) is a written proof with exact arithmetic checks. [ThirdFloor.lower_of_fibers](ThirdFloorLaw.lean) is a conditional Lean theorem. The geometric and probabilistic hypotheses have not all been instantiated in Lean.
* The three [physical examples](diagnostics/physical.md) use deliberately chosen attempts. Their shortfall is zero by direct bounds despite three exceedances. In [176 trace records](universal/l3retry.md) there were 138 distinct physical arrays. The direct rotation bound on each gives rejection at most .145687, hence zero shortfall. No sampling estimate at scale 2⁻¹³⁶ follows from the traces.
* [retained.py](diagnostics/retained.py) enumerates 2,621,440 histories in a reduced process, with five initial states, two shared setups and three tables of three proposals each. All four backward probabilities agree with the direct counts. It also checks the sharp error over every Boolean continuation on the four draw values, six choices of cap, all five admission levels and two cumulative grids. Resampling setup changes exhaustion at initial state 1 from 408367/524288 to 731671/1048576 and at state 2 from 16269/32768 to 148723/262144. These are exact diagnostic checks on a toy process.
