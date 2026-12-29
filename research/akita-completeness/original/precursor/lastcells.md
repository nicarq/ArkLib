# Fifth-stage exhaustion without the two earlier binary ranks

**Which hypothesis does this eliminate?** This removes B₂, V₂ and the L3 admission floor from the whole fifth-stage estimate. The L4 floor can be 1/200. Thus both versions of the fifth field in [TierBudget.lean](../TierBudget.lean) can use the same calculation. This version still requires F₂, F₃, B₃, V₃ and d₄=0. [The reduced version](narrowgrid.md) removes full F₂. The [unrestricted proof](../unrestricted.md) needs to pay for their absence or bypass them.

Fix any input and query before setup. Use the same reached law, including first passage, as in [Challenge.lean](../Challenge.lean). Let A be the intersection of the five indicated rank conditions on reaching the respective readings. On the left take zero when the fifth stage is unreached. Then

    E[1{A, p₄≥1/200, reach X₅} (1−p₅)⁴⁰⁹⁶] < .68 · 2⁻¹³³.

All ranks use the order of [images](../images.md), [three](../terminal/three.md) and [earlier](../terminal/earlier.md). In particular a deficient reading still constrains later fibers by its actual value. This is a written proof with arithmetic checks. No change is made to any level of the prover.

## The twelve cells

First pay exp(−96) for E₅≥47,009,140 by [penultimate](../terminal/penultimate.md), since d₄=0 gives C₄=0. On the remaining event use [joint](joint.md) through its bound on a monomial of the 64 even factors at a specified ceiling x. Replace its L4 first-success multiplier 40 by 200. This multiplies the odd-column exception by five, giving 5 exp(−96), and changes the multiplier 45 for the final positive integrals to 225. Its point exception remains 2⁻¹³⁹. Those three costs are external. The part using F₃, B₃, V₃ and the T₄ comparison is unchanged.

The only remaining statistic using the earlier law is the maximum X of the twelve low cells from the first four rows of the L4 opening. Each is one of the three even radix-64 digit energies, at positions 0,2,4, of 128 prime words, with 32 single and 96 double weights. The uniform ceiling is 224·1024. X is known at the pre-T₃ record with the fresh endpoint exposed. As in joint, the mask class of the prospective L4 proposal is independent of this record in the positive comparison. Remove point restrictions by positivity when applying an upper bound on a larger domain.

Use the actual subprobability through reach of X₄ with F₂. Only after the later bounds have been applied in the original observation order, the 24,576 bits following T₂ in X₃ may be treated as an arbitrary function of earlier setup data and of T₂ in the remaining integral. At p=2³²−99, K of size Q=p⁴, write u for the lowest of the eight independent K axes, and v for the other seven. Keep one of the four opening rows at a time. The 128 vertices in v have column functions of u that are affine in the 32 logical lanes. At u₀=32/33 the columns times 33 are linear recombinations of the preceding response on passage. In row r the j-th vertex uses response position 128r+j. See [masklist](../terminal/masklist.md). The four complete T₂ donor rows 7…10 have independent 16-way coordinates on the comparison grid. For a positive exceptional event at these recombinations the union over 4096 prospective L3 masks and the density cost are below 4100. No outside price is paid on the constant Fourier coefficient of a square against the actual subprobability.

## Four prospective draws remove a common translation

On row 1 select m physical pairs, or k=2m logical lanes. Outside mass below 2⁻⁹⁷, **every** such projection has affine rank at least ⌈3k/4⌉ over K at u₀. This failure price will be used only with a further factor 1/Q.

Indeed fix the other masks and independently draw the four donor masks four times. These are auxiliary copies before selection. Fix the entire setup and suffix across the copies. If all four affine ranks are below 3k/4, the four spaces of K-linear forms constant on their respective columns have dimensions summing to more than k. There exist forms gᵢ in them, not all zero, with sum zero. The three stacked column differences from draw one therefore lie in an affine hyperplane in K^(3k). These differences have no suffix term. This argument is about the linear recombinations only. For the counting upper bound, define those directly by linear response, dropping any requirement of passage.

In each of the two factors of the negacyclic ring require the three rows of mask differences to have full row rank over that factor. Given previous draws with the required rank, the forbidden next mask tuple on either factor lies in a translate of a subspace of dimension at most two in four coordinates. Project to two pivot positions. The colex alphabet of size L=2¹²⁹ stays injective on each factor by [masklist](../terminal/masklist.md#direct-sums-from-random-masks). Hence the next forbidden probability is ≤2/L². If the single-draw failure probability at fixed data is a, the probability all four fail with these ranks is at least (a−2/L²)₊⁴. Use convexity before unconditioning the data.

Conversely for fixed such masks the three differences are a surjective prime-linear map from four donor cells to three, since the packing maps are invertible and the ring splits into the two fields. Selecting k lanes of each keeps full rank 12k over the prime field. Each new sample hits a prescribed affine space of K-codimension t with probability at most 16⁻⁴ᵗ by independent pivots. Samples at different j use disjoint T₂ cells. The stall count of [combine](../terminal/combine.md) bounds rank failure on the 128 samples by 2·16^(−4(128−3k)). Taking fourth roots, then the union over pair subsets and the external price, gives at most

    4100 · 2¹⁶ · (2/L²+2·16^(−(128−96))) < 2⁻⁹⁷.

In each of rows 0,2,3 only use j in [16,80), where the binary suffix is absent. A single mask draw and one donor suffice for rank 32 on these 64 samples at price of failure ≤8200·16^(−4·32). In every row the following splitting set E depends on the earlier data, independently of the fresh point. Use the empty set on rank failure. Otherwise in row 1 choose for every pair subset a maximal nonzero minor of the columns of vertex differences over K(u). Exclude its roots. In a clean row only one order-32 minor is needed. Thus |E|≤e=32·2¹⁶. At every u outside E the ranks are the generic ones. The sets E for different rows can differ.

## The constant low slice

Use [projective](../terminal/projective.md#cancellation-on-the-high-axes) with the bounds of penultimate. For every fixed nontrivial prime character, the absolute signed expectation off E, apart from the possible single constant slice, is bounded by

    2/Q^(3/2)+(10⁶+6e)/Q²+7·2⁻¹⁴⁰/Q+2⁻²²⁶+2⁻⁹⁷/Q < 2⁻¹⁹⁰.

The last term pays for any constant slice on rank failure. In a clean row there is no other constant slice. In row 1 we need the following weighted estimate for its occurrence. The square is expanded only after restricting to u outside E, so the zero character still contributes at most its independent square expectation.

For one of the real envelopes f centered at the specified integer in [cells](../terminal/cells.md), put A≥Σ|f̂|, d≥|f̂(0)| and V≥E f² under a uniform prime word. A hit in the normalized Fourier expansion of one power of the weighted sum selects a pair proportionally to its weight, then one of its eight words uniformly and a frequency with subprobability |f̂|/A. There are four single and twelve double pairs, so the pair denominator is 28.

For l hits in one pair let cₗ bound the maximum atom of the total in the two K lanes, and bₗ that of its image under **any** nonzero K-linear functional. The same bounds apply to affine constraints. Use H≥√(V/2)/A, since nonzero coefficients occur in conjugate pairs.

* For l=1 use c₁≤max(d/A,H/8). For even l bound cₗ by the l-th moment of the mean of eight independent single-word characteristic functions on uniform dual arguments. This is Fourier inversion with real characteristic functions, exactly as in [finish5](../terminal/finish5.md). Their absolute values are at most one, the mean at most d/A and each moment of order at least two at most V/A² in absolute value by Parseval. For odd l use Cauchy on the neighboring even moments. Take the running minimum since convolution has mass at most one.
* Under trace duality the frequency directions are the physical coordinate forms. A nonzero K-linear functional on their space evaluates them on a primal K-line. At most one physical direction vanishes under any such functional. Indeed in the stride-16 coordinates of [finish5](../terminal/finish5.md), two distinct basis monomials would have to have zero alternating product under star, impossible since Y has order 16. Among the nonzero images at most two can share a prime line, by the subset rank bound checked in [mat5.py](../terminal/mat5.py) applied to the dual line. Thus b₁≤max(1/8+d/A,H/4). For l≥2 also use bₗ≤(1/8+d/A)²+V/(4A²). The zero mass squared gives the first term. Each nonzero atom has at most two contributing sites, so Cauchy and Parseval give at most 2·8V/(8A)² for their sum of squares. Apply Cauchy to the convolution of two hits and then use the mass bound one.

Put a₀=1 and aₗ=max(√cₗ,bₗ,1/25) using these nonincreasing bounds. Order the pairs by decreasing hit counts lᵢ. Let rᵢ be the rank increase of their column functions modulo constants in this order, off E. Then rᵢ∈{0,1,2}, and each prefix has sum at least 3i/2. At fixed u outside E process pairs in reverse order. Given all later frequencies, their accumulated function plus the present one must lie in the span of the preceding pairs. This imposes rᵢ independent K constraints on the present frequency vector, costing ≤a_{lᵢ}^rᵢ. These are necessary conditions, so no conditioning of the unused frequencies is needed.

For **some** u outside E, perform the same membership tests first over K(u). An identity costs the same upper bound by evaluating at any fixed point outside E. At the first failure of identity, a nonzero augmented minor of order at most 32 gives at most 32 possible u, determined by the frequencies already examined. Indeed if the preceding rank is 32 the whole row is already in its span. Give up the cost of this one pair and continue at each candidate outside E. Including the all-identity case gives the bound

    (1+32·16·25²) ∏ᵢ a_{lᵢ}^rᵢ ≤ 2¹⁹ ∏ᵢ a_{lᵢ}^(3/2).

The inequality follows by summation by parts using the prefix ranks and nondecreasing a_{lᵢ}. This procedure does not pay Q for the unknown slice.

Let hₙ be the minimum of one and the expectation of the last expression for the multinomial distribution of n hits. [slicecharge.py](slicecharge.py) computes this by integer binomial convolutions with the sixteen factors rounded up at 10³⁸. Use hₙ=0 in the other three rows. For the normalized sum Z=Σw f/6240 the resulting square bound off E is

    E_ind P(Z)² + Σₙ |[zⁿ]P²| (224 A/6240)ⁿ (2⁻¹⁹⁰ + hₙ/Q).

Use the [cell certificates](../terminal/cells.md#tail-certificates) unchanged except for this error and centering the peak model at 166 with A=1552. The alias sum and the mean error below two justify that A. The same exact bin counts with the 1/15 error give d,V. For each plane minimize over its eligible models. Sum the twelve tail probabilities and cap at one.

## Removed low values and Boolean faces

On success of the rank tests each row has a minor of size n=24 or 32 nonzero at u₀. The sum over all roots of its rank losses is at most n, since loss k forces multiplicity at least k in the determinant by constant row operations at the root. Thus at most one low value per row has rank below 12. Pay the full ceiling at these four possible values, once per row. Elsewhere on E choose 48 independent prime word functionals before sampling the remaining axes. At rank ≥12 the vertex differences span this many prime directions of the **dual** evaluation map to the K-valued functions modulo constants, by restriction of scalars. The 128 physical coordinate forms span that domain. Consequently each nontrivial prime character on the chosen coordinates costs at most 8/Q by multilinear differentiation.

For n selected words use single weights on the first min(n,32) of them, including all actual single weights among those selected, and double weights on the rest. Write w for the resulting weight sum. Charge (224−w)1024 for everything else, including any downgrades. For x above that charge plus 341.5w, bound the tail by even powers through 20 of the excess. The numerator for power j is bounded by the independent centered digit-grid moment times ηⁿ plus 8(12000w)ʲ/Q by the true digit Fourier bound in cells. Take one below this range. For n=48 sum over three planes and cap at one, with total multiplier 4e/Q.

For u=0,1 pay the full Boolean ceiling. On any of the other fourteen single Boolean faces, use the 64 vertices on that face. In **each** row apply the same difference proof with two draws, all 32 lanes and one mask difference. Failure of rank 16 at u₀ costs ≤4100(2/L⁴+2·16^(−2·32)). Its order-16 minor excludes at most sixteen u, now uniform. Thus across four rows the additional face failure is below 2⁻¹²⁰. Apply the n=64 word estimate at x=200,000, with the sum over all twelve cells. These are upper bounds on the whole face, with the other axes unrestricted. No marginal tail has been multiplied by the probability of fixing one of its own coordinates.

## Arithmetic

Use [lastcells.py](lastcells.py) and the earlier checks of joint, penultimate, masklist, cells and mat5. The replay section is `mask_differences`. For each mask class use the least ordinary price in joint for integral b from 10 to 114 at ceilings 90,000 through 229,000 in steps of 1,000 and finally 229,376. The script verifies monotonicity before integrating by the successive price differences. The exceptional low values use this same sum with their respective masses. Use the larger of the two single-Boolean layout prices after minimizing each over b from 10 to 49. On the fourteen high-axis faces charge the price at 200,000 plus the price at the ceiling times the conditional tail. All prices include the original mask-class costs and the multiplier 225 before adding the external terms.

| Contribution | Upper cost in units of 2⁻¹³³, rounded up |
|---|---:|
| Ordinary off the removed axes | .252662 |
| Removed values with at least twelve lanes | .001593 |
| Remaining ordinary values | .038216 |
| Two low Boolean faces | .236513 |
| Fourteen other Boolean faces | .000026 |
| Common point discard | .015625 |
| Odd-column exception | .110584 |
| Energy exception | .022117 |

Only the final display uses rounded values. Summing the rational upper bounds proves the stated claim.
