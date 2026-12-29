# Removing the no-axis condition on low bands

Use the low-band experiment and notation of [spanrun.md](spanrun.md). Require only the second test, that S on the complement of B has rank at least Q₀ on each sign. Work on the actual T branches satisfying it. The following is a separate upper comparison per band with a common exclusion below **2⁻¹⁵²**. Run [blocked.py](blocked.py), [digitline.py](digitline.py), the checks of spanrun.md and [modulation.md](modulation.md).

Let C be all keys of the free products as in [digitline.md](digitline.md). Test the attainable Y space after also freezing C.

* If it has no coordinate axis on either sign, the full 128-word image has a uniform comparison.
* If a middle axis survives, the full image has a uniform comparison.
* If an endpoint axis survives through the **entire** band, the full image has a uniform comparison.
* In the remaining case **any fixed 64 scalar coordinates** of the image have a uniform comparison, separately for each choice. This last case has an endpoint axis through C but none through B. The same estimate holds on any predetermined rank-64 linear projection.

## Axes surviving a freeze

A surviving middle axis is free through its own eight keys and the eight peers. Use modulation.md. Through the entire band a free endpoint works by the hash in [halfspace.md](halfspace.md).

An endpoint axis through C is free through its own four keys and all peers as well. Hold just those keys and peers and fix the opposite sign. Its visible half has 1024 independent uniform scalar words. For each character the summands from the other products are affine linear on this leaf, giving zero or an arbitrary linear modulation as in [onefresh.md](onefresh.md). Apply exactly that fourth-moment estimate on the 1024 words, with mean squared coefficient at most

    [q (2³²/q)⁴ c⁸]⁵¹²,    c=Σ_{|i|<16} (16−|i|)²/16⁴.

This is below 2^(−2048−336). Parseval on 64 coordinates and Cauchy give variation below 2⁻¹⁶⁸. One bound for each of two endpoints suffices at each band, since the majorant after dropping the leaf indicators uses only the four keys and is the same for either choice of free sign. The sum of squared coefficients can be taken before applying the square root to the disjoint T branches.

## All axes removed

When there were no axes even before the freeze, use spanrun.md. Otherwise suppose the full image fails the affine rank test through T,Y. By digitline.md the rank loss dₛ of S on deleting B grows by at most one when we add coordinate equations for C. Indeed these extra equations add only the rank of the projection to C of the directions through T,Y, and do not change the columns outside B. Write d′ₛ for the new loss. Use this implication only in bounding the original affine rank failure.

Apply the packet run bound of spanrun.md to the augmented system, with the equations for C treated like fixed rows. They require no additional native packet observations. Enumerate the ≤512 possible C in the earlier prediction tests. The same k bounds the original conditional native rank increments from below and is bounded above by the run table at d′ₛ. More explicitly, dₛ≤tₛ+k still uses the original, unaugmented rank. For the run table use tₛ−1 in place of tₛ on any sign which had an axis, and tₛ otherwise. These upper bounds on the new attainable rank hold by the disappearance of all axes. The no-axis table is monotone as a bound in this parameter since any smaller basis extends to an index set of the indicated size and the per-run estimate is min(|A∩I|,max(0,|I|−1)).

Set e=minₛ ηₛ(E) for the original endpoint increments. This can now be two. The checker considers all sign ranks and whether both signs had axes, using that e=2 requires axes on both signs. Each sign bounds the same k. It gives

    d₊+d₋ < 8(t₊+t₋−e)

except possibly e=t₊=t₋=2 with d₊=d₋=8. In that case the only varying products are the endpoints, both free. Thus d′ₛ=dₛ by digitline.md. On each sign the new attainable rank is zero or one, with the nonzero case a line supported on the two endpoints without either axis. Apply the zero-rank run table or the improved endpoint table for rank one. Both give k<6, contradicting dₛ=8.

This proves the full comparison by the conditional affine count of [everyraw.md](everyraw.md). The arithmetic includes the extra 512 choices in the prediction tests, the endpoint variation estimates and room for the earlier exclusions. These comparisons concern separate outputs before any subsequent stopping indicators. They give neither a comparison for the full image on the last branch nor a price for failure of the retained exterior rank test.
