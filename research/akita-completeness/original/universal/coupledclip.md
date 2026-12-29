# Keeping the dependent L2 output together

**Retired for unrestricted L3.** The [block 315 example](productfloor.md#the-capped-joint-estimate-fails-as-well) puts more than 2⁻⁶⁶ on the left side of (1), even with the common submeasure. The implication below is valid, but this premise is false.

Use the unchanged challenge of [TierBudget](../TierBudget.lean). For the third field, [SplitMoment.third_of_coupled](../SplitMomentLaw.lean) removes the need for all three separate moment bounds (1) of [splitmoment](splitmoment.md), including the response estimate ruled out by [the six-slot example](maskfloor.md). One estimate below fails. The theorem in Lean is conditional on the price implication, fee, paid image bound and this estimate. The angular implication and image argument use written proofs with arithmetic checks.

Fix any coefficient table and ordinary query before setup. Use the two-pass law of [outputlaw](outputlaw.md). The prefix x comprises the shared setup, points other than the fresh endpoint, and the first two prospective mask proposals. Use zero density on failed prefixes. Restrict the passing law to the common submeasure of [heldbands](heldbands.md) and [mixedsix](mixedsix.md) used by splitmoment. Denote its density relative to the original prefix law by d(x), between zero and one. The mass lost on passing prefixes is at most 2⁻¹⁴⁹⁰+2⁻¹⁴⁷.

For each option and subset i in splitmoment with size at most twelve, let wᵢ be its **unnormalized** weight. Thus ∑wᵢ≤W=8·2⁻¹⁶⁰+512·2⁻¹⁷³. A singleton has both an ordinary term and a large term, with different rates and centers. Use Bᵢ, Oᵢ, Jᵢ, Hᵢ from that note. These are functions of the prefix. In particular Bᵢ includes the pass indicator *inside* the expectation on prospective L2 masks, and Oᵢ averages the product using a single fresh endpoint.

## One unpaid bound

It suffices to prove

    Eₓ min(1, 2⁻²¹ d(x) ∑ᵢ wᵢ (Bᵢ Oᵢ Jᵢ)²) ≤ .739 · 2⁻¹³⁶.                 (1)

The same test can use the full passing prefixes in place of the common submeasure. A large Bᵢ can be offset by an opening or another image on the same prefix and test, and an expensive prefix costs at most its mass. The earlier trim need no longer be chosen separately. Squaring occurs after both fresh averages. No earlier conditional uniformity of the 174 unpaid products is asserted.

## Proof

Use [SplitMoment.Test](../SplitMomentLaw.lean) with events indexed by i, weight d(x) wᵢ, covered factor Hᵢ and other factor Jᵢ. For the response and opening use the integrands defining Bᵢ and Oᵢ, respectively. By the angular implication of splitmoment, the resulting raw sum covers the retained density of the bad event on the three proposals off the angular exception. The remaining error can be the rejected fraction on passing prefixes outside the submeasure plus the angular exception there or inside it. Its integral costs at most

    (.00049 + 2⁻¹¹ + 2⁻¹³⁵⁴) · 2⁻¹³⁶ < .001 · 2⁻¹³⁶.

At fixed prefix, [separate](../SplitMomentLaw.lean) uses independence of only the two fresh draws to turn the raw sum into d(x) ∑ᵢ wᵢ Hᵢ Bᵢ Oᵢ Jᵢ. Compare each product by

    Hᵢ Bᵢ Oᵢ Jᵢ ≤ 2¹⁹ Hᵢ² + 2⁻²¹ (Bᵢ Oᵢ Jᵢ)².

Since the true conditional probability is at most one, each sum of nonnegative charges can be capped at one. The first term costs at most 2¹⁹ W by the 126-image comparison of splitmoment, equal to (129/512)·2⁻¹³⁶. The second term is exactly (1). In units of 2⁻¹³⁶ the sum is at most

    .001 + 129/512 + .739 = .991953125 < .992.

The transfer [Stock.fresh_exceptional](../DrawLaw.lean) now gives the third field. For comparison [other_three](../SplitMomentLaw.lean) shows that even before capping, the response, opening and image moments in the earlier proposal would imply the requisite bound on any part where they held. The converse is unnecessary.

There is a caveat about the cap. In the [six-slot example](maskfloor.md), the particular large singleton lower bound B≥.995·1.006⁶²⁷² by itself has square below 2¹⁰⁹. At its weight 2⁻¹⁷³ it need not activate the cap. The joint test must still account for O and J in such cases, or use information beyond that lower bound. The [512-column endpoint test](shortendpoint.md) retains all the image costs and avoids squaring. It also fails on block 315. Neither approach implies that the original protocol fails anywhere.
