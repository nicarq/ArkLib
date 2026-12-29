# Using 62 joint products and two marginal products at L4

This estimate is for the original experiment and caps. Assume the weak lift or the listed [damaged lift](../universal/damaged.md), use the actual first passing proposals and require p₃≥1/40. Keep the four-row faces of [onerow.md](onerow.md), omitting M=[208,224) as in [lastpair.md](../universal/lastpair.md). That comparison covers all fixed matrices F under these lifts. In particular it does not require activity in any specific row, independence of every chosen product or any restriction on the query.

There are **remaining tests**. Require the stated spectral bounds below, the opening and correction bound U+Δ+229712 B≤935000, and the T₃ comparison of onerow.md with C₃≤Δ. Here U is the energy of the eight openings outside the four protected rows. The estimate is joint with all these tests. It does not price their failure or failure of the initial lift. It does price the fixed-row comparisons of lastpair.md. The separate trace bounds and any additional prior exclusions are treated as in [pairedtrace.md](../universal/pairedtrace.md).

## Two matrices on the same prospective masks

In the actual exterior comparison put just the 496 chosen cells at packed logical means. Let A map the 12 mask rows c to the weighted raw response, and G=AᵀA/10⁶. For mask row j subtract 1.75 times its physical energy in millions on its 128 diagonal sites. Write C for the resulting matrix and a for 54.25 times the total energy in millions. Then cᵀGc=a+cᵀCc since every row has exactly 31 signs.

Choose a real symmetric matrix C₀ commuting with the simultaneous signed shift by four, known **before** the two products on M in their marginal in lastpair.md. It can depend on X₂ and the L2 selection, point, openings and other retained data. It cannot depend on the prospective L3 mask. Put C₁=2C−C₀. Use a₀,a₁ from pairedtrace.md. The identity

    a+cᵀCc = (a₀+cᵀC₀)/2 + (a₁+cᵀC₁)/2

is pointwise, whether or not the two summands are positive. C₀ may be obtained by setting additional digit cells to means and making the corresponding diagonal subtraction. The constants aᵢ need not be the traces of these new matrices.

Require the plane, residual and marked-row conditions of [mixedcost.md](mixedcost.md) on **each** Cᵢ, in place of its centered matrix. For precision the leading plane and its profile are those of [rowschur.md](rowschur.md), with λ≤23. Use the bounds 89,350,3.9,.11,.175 on the residual and 10,.75,37,.15 on each potentially marked row. The residual test only needs a dominating V with the stated plane bounds and positive semidefinite diagonal blocks, as in [rowtier.md](rowtier.md). The matrices and the event of these tests must be measurable before c. In the first average retain the C₁ tests and in the second the C₀ tests. Require

    log E 1_good exp(.096(aᵢ−1090)) ≤ Lᵢ,    (L₀+L₁)/2 ≤ L.

The first expectation for i=1 is on the exterior measure after the 62 products have been integrated. The expectation for i=0 uses only data retained in the M comparison. Earlier indicators can be removed separately. The same L need not bound the two moments individually.

## Results

Use one line of this table. Every line gives both L4 entries of [TierEstimates](../TierBudget.lean) on its stated event. The fourth column is a lower bound on minus the natural log of the mass of p₄<1/200. The bound on the mass of 1/200≤p₄<1/40 is below 2⁻¹⁰⁸. This uses no change in the retry count.

| L | Rows with marked tests | Additional conditions | Negative log |
|---:|---|---|---:|
| 14 | 6,7,8,10 and the M donor | none | 90.35 |
| 14 | 6,7,8,10 | B₃,V₃ after T₃ | 91.19 |
| 15.8 | 6,7,8,10 and the M donor | B₃,V₃ after T₃ | 90.17 |
| 16.4 | 6,7,8,10 and the M donor | full T₃,B₃,V₃ | 90.40 |

For the first row the same 90.35 bound holds for **all** p₄<1/40. The other lines use the binary comparison of [tierprice.md](tierprice.md) for the two B₃,D₃ pairs and first two compression reductions with the indicated ranks. The last uses the variance argument as well. In the variance case Δ may be taken zero. Run [reflected.py](reflected.py) after mixedcost.py, signedlag.py and tierprice.py. On the weak and damaged hypotheses with δ≤14, the trace requirement for the first row follows from pairedtrace.md and the seven marginal comparisons. No incidence estimate for the two matrix tests follows from that calculation.

## Separating only the missing columns

As in onerow.md, apply the first-success charge 40, the tilt s=.9·step·10⁻⁶ and the T₃ comparison. On the original exterior before any replacements, discard a projected mask length squared above 51 on either eligible plane, at combined cost ≤80 exp(−108). Each test uses an unselected fresh proposal, and the actual original exterior including its binary readings before that proposal. Keep the eligibility and clip indicators as functions of the exterior at each prescribed binary value during the [hashlaw.md](../universal/hashlaw.md) comparison. Charge its setup exceptions and the additional rank price of lastpair.md once, as bounded events.

Use the two Gaussian and rounding integrals of onerow.md on the 496 columns **only**, retaining M and all other exterior data. All 256 protected columns are still present. The positive comparison in hashlaw.md holds with those 496 because at least 256 distinct high columns are available and the M factors are constant at a specified first B₂ value. The clip for the Gaussian integration still costs 1000/999. The rounding correction may retain the old 114688 and 400000 bounds, which are sums of nonnegative scalar bounds. Use t,t_d from [tworow.py](tworow.py) with one donor, the appropriate signed rounding class and trace 496·12152·85/4. The raw charge outside M is t times its weighted squared norm at donor means.

On M write z for the unwrapped response, r its balanced residue modulo 32 and w the output weight. Put W_M=Σ wz² and L_M=Σ wr². On passage let φ=s/1024 and ε=t/φ−1>0. Then the response contribution on M obeys

    s R_M = φ Σ w (1025 r²+z²−2zr) ≤ t W_M + y L_M,
    y = φ (1025+1/ε).

Combine with the other columns. Round t in millions upward to t′ in units of 10⁻⁷ as in mixedcost.md using nonnegativity of the **original** squared norm first. In the remaining comparison measure use Cauchy on

    exp(t′(a₁+cᵀC₁c)),   exp(t′(a₀+cᵀC₀c)+2y L_M).

The desired expectation of the geometric mean is bounded by the geometric mean of the two expectations, retaining the relevant indicators in each. This separates L_M without doubling the coefficient of the whole quadratic form. No hypothesis on a conditional law of M given C₁ is used. At fixed exterior, both quadratic forms admit the same rowwise Gaussian and marked-mask prices with their own planes. These need only the residual upper comparison, not positivity of Cᵢ. The two trace terms together cost t′ L/.096 by Hölder from zero. The scalar constants and the low price on M are handled next.

## The second expectation

Drop the restrictions involving the unused exterior and C₁. At fixed c the [two-product marginal](../universal/lastpair.md) gives the 16 independent logical cells of M, with their respective translated responses. The density η^(2·128) is covered even before taking the square root by the unused T₂ grid density in onerow.md. All other factors here, including the second matrix, are fixed in this comparison.

Use [signedlag.md](signedlag.md) on *untilted* digits. Let d be the applicable lower bound on the signed distance, at least one, and Z the centered low energy of one column. Then E Z≤224(171·.66³¹+.033/2)=μ and E Z²≤V_d. For x≥2y rounded up to the next 10⁻¹², c₀=19400 and β=.003,

    E exp(xZ) ≤ 1+xμ+V_d (exp(xc₀)−1−xc₀)/c₀² + exp(−(β−x)c₀)H,

where H is the product of the 128 larger parity averages of exp(βw(16−|j|)²), j in [−8,7], times exp(−β·224·85.5). This is the positive Taylor bound up to c₀ and the larger-lift estimate of signedlag.md on the tail. Rounding x up is for the **uncentered** moment. Thus pay eight times x·224·85.5 plus eight times the logarithm of that upper bound after Cauchy. This is uniform in all shifts, including the other masks at those columns.

## Classes and retry costs

Use [mixedcost.md](mixedcost.md) with the four donor counts 11,9,7,4 in units of 16. There are 240 ordinary and 256 protected columns. The steps and the marked-row multipliers are unchanged. In the four-mask version always use V₁ for M. In the extended version include the M donor also in the minimum distance test. It is row 9,10 or 7. The rate-36.5 tests and rate-30 tests are still applied only to the original four. Thus classes 8 and 7 use V₇. At classes 6 and below use V_d. If row 9 is an extra possible first mark, in the single-mark class 6 one may ignore one of the four passing grid tests chosen to minimize the charge in that summand. The extra cost is at most a quarter of the four-term sum. In the two-mark class 6 there are at most sixteen ordered pairs instead of twelve. Lower classes have at most five first marks. A common factor 4/3 for classes 1 through 6 covers all increases. This argument uses the original independence of the prospective mask rows, before first success.

The first line uses the unconditional energy implication E₄≤25033103 ⇒ p₄≥1/40 from [uniform.md](../uniform/uniform.md), with the original binary maximum 41664. Under the additional binary comparison multiply the scalar price by tierprice.binary(s). For the last line also multiply by tierprice.shape(s), paying the T₃ exclusion 2⁻¹³⁸ before all tilting. The script verifies the tilted-word moment bounds at the slightly larger endpoint 2s=.0001872. Moderate scores can always use the original energy implication. This sums ten class bounds with the endpoint, rank and plane exceptions. The final comparisons against the probability budgets use rational upper exponentials.
