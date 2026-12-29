# Sampling up to twelve distinct columns of the actual output

**Retired for unrestricted L3.** The [block 315 lower bound](productfloor.md) contradicts (1) on all eleven rows, including the direct row. The truncation lemma remains valid.

This is a sufficient condition for [Stock.TierEstimates.third](../TierBudget.lean) via [Stock.fresh_exceptional](../DrawLaw.lean). It removes repeated columns, the separate maximum, the source counts, angular classes and any need to establish a product comparison for realized response digits at fixed setup. It **does require** an estimate before the L2 draw, stated below. No step of Akita changes.

Fix any input and ordinary query before setup. Take the [fresh law](outputlaw.md), including the passing indicators at L0 and L1. Use the [physical energies](../columns.md) Vⱼ of [the two-event calculation](rotationgain.md) with the binary allowance 224 at 80≤j<272. Split

    Vⱼ = Zⱼ(ξ) + Oⱼ(u) + Tⱼ,

where Z is the six actual response contributions, O is the opening plane (zero at j≥240) and T comprises all image planes and the binary allowance. Here ξ is a prospective vector of the 30 L2 masks and u the fresh point of [EndpointLaw](../EndpointLaw.lean). They are independent given the earlier data. The conditional response calculation uses the actual truncated colex supports, not the later filtered law. The selected addresses within Z may overlap across j. Let nⱼ be 10 below j=80 and 9 otherwise. In the ordinary rows of the table retain the fixed structural selector σⱼ of rotationgain. In the direct row set σⱼ=0 and use the direct rotation prices for all columns.

## One statistic on the earlier law

Choose a row of the table before the experiment. Set d₉=256, d₁₀=40. Select an auxiliary set A by independently including column j with probability 1/(1+dₙⱼ). This is only a probability distribution on subsets for weighting terms in an integral. Its expected size is below four. **Do not condition on its size.**

Before L2, compute for each A of size at most K

    B(A)= E_ξ [1{L2 pass} r^(∑_{j∈A} Zⱼ(ξ))],
    O(A)= E_u r^(∑_{j∈A} Oⱼ(u)),
    W(A)= B(A) O(A) r^[∑_{j∈A}(Tⱼ+4816σⱼ−Cₙⱼ)].

The pass indicator may be relaxed to the needed coordinates. No conditioning on successful trials is used. B and O depend on X₂. T uses the same setup as X₂. The disproved sufficient condition is

    ∫₂ E_A [1{|A|≤K} W(A)] ≤ .99151 · 2^(b−136).                      (1)

Here ∫₂ denotes integration on the first two fresh passes. This condition involves neither the realized opening nor the realized response. It applies even to inputs with no complete active packets. Computing the exact integrals could be expensive.

| K | r | C₉ | C₁₀ | b |
|---:|---:|---:|---:|---:|
|12|1.0016|47800|53100|146|
|12|1.0020|49700|55000|148|
|12|1.0025|51000|56300|148|
|12|1.0030|51100|56500|175|
|10|1.0025|49400|54700|181|
|8|1.0025|48300|53600|176|
|6|1.0040|48200|53700|219|
|12|1.0025 **direct**|49500|54800|141|
|12|1.0030|51700|57100|141|
|12|1.0025|51100|56400|141|
|12|1.0020|50000|55300|141|

## A bound on the sum through degree K

For a realized witness put

    wⱼ = r^(Vⱼ+4816σⱼ−Cₙⱼ) / dₙⱼ,     D = ∏ⱼ (1+1/dₙⱼ),
    P(x)=∏ⱼ(1+wⱼ x)=∑ₖ eₖ xᵏ.

We use the following elementary inequality for any strictly positive weights. For 1≤K≤12,

    min_{0<x≤1} x^(−K) P(x) ≤ 16 ∑_{k≤K} eₖ.                        (2)

For K=12 the bound also follows from [ShortProduct.truncate](../ShortProductLaw.lean). For the written proof at all indicated K, k eₖ/eₖ₋₁ is decreasing. This follows from log concavity of P and all its derivatives on the positive half-line, since they have only negative real roots by Rolle's theorem. Apply (log P⁽ᵏ⁻¹⁾)″≤0 at zero by continuity.

Set x=min(1,eₖ₋₁/eₖ) using k=K here. When x<1, multiplying the ratio bounds to the right and to the left of K gives

    eⱼ xʲ / (e_K xᴷ) ≤ K! K^(j−K)/j!.

Summing gives at most K! exp(K) / Kᴷ <16 by the checker and exp(1)<11/4. When x=1 the same ratio estimate holds for j≥K, so leave the earlier coefficients unchanged. This proves (2).

## Certificate for all energies and scales

Let Pⱼ be the price from [rotationgain](rotationgain.md), in ordinary units with saturation at 512. For the direct row use [the direct tables](../l3/rotation.md). For every realized vector with ∑ Pⱼ>499.2, [shortproduct.py](shortproduct.py) verifies

    K s + ∑ⱼ log_r(1+wⱼ r^(−s)) ≥ log_r(16 · 2ᵇ · D)   for every real s≥0.       (3)

For clarity, take an integer goal G with rᴳ≥16 · 2ᵇ · D. Start with H=⌈G/K⌉, which covers every s≥H. For an integer a≥0 and each type n take the minimum mₙ of

    floor_lower log_r(1+r^(v+4816σ−Cₙ−H)/dₙ) − a P

over both possible flags and every price bin. In the direct case use only the indicated table and σ=0. The argument v is the lowest energy in the bin, including the first energy for saturation. The notation floor_lower denotes a certified integer lower bound. All 512 contributions to (3) together for any s≤H are bounded below by

    L=floor(499.2 a + 432 m₉ + 80 m₁₀).

The checker finds one a by bisection. The bound uses just that value. Lower H to max(0,⌈(G−L)/K⌉), proving (3) on the whole intervening real interval. Strict descent is checked until zero. All powers are rounded outwards with 128 fractional bits. An integer logarithm lower bound j is used only when the upper power at j lies below or at the lower argument, with j=0 always available.

Use x=r^(−s) in (2) and (3). Consequently ∑_{k≤K} eₖ / D ≥2ᵇ. The left side is precisely the expectation over A of

    1{|A|≤K} r^[∑_{j∈A}(Vⱼ+4816σⱼ−Cₙⱼ)].

On the three fresh passes, p₃<1/40 implies the price antecedent off the common rotation exception of at most .00049 · 2⁻¹³⁶. The direct row has no such exception. Integrating the nonnegative expression on all three fresh passes yields the left side of (1) with exact passage, and at most that side for the relaxed version. Therefore (1) suffices for the .992 · 2⁻¹³⁶ [fresh target](outputlaw.md). The rotation comparisons and actual upper estimate (1) are separate from the arithmetic check.

For example, with K=12, r=1.0025 and the 51000,56300 centers, the required right side of (1) is above 4061. This slack describes the scale of the normalized integral. It does not estimate a failure probability on its own.
