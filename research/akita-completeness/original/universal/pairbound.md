# L3 through radius 13,000

Under the [weak lift](suffix.md) with arbitrary fixed input rows F and arbitrary query, use the event

    exceptional endpoint of divisor, or ordinary endpoint with max N₊ ≤ 13,000.

Here N₊ is the [translated two-cell norm](mixedpair.md) of the actual L2 proposal at first passage. Its high destination is j=(3k+2) mod 512 as in [columns](../columns.md). In the original experiment the joint mass on this event with p₃<1/40, **plus** the L3 exhaustion contribution from p₃≥1/40, is below .762·2⁻¹³⁷. This applies separately for each fixed qualifying returned root proposal. Both the larger ordinary radii and inputs failing the lift still require analysis. The [assembly](../assembly.md) targets 2⁻¹³⁶ in total for the early field at L3.

Apply [phasegain](phasegain.md), retaining the schedule of [phasetable.py](phasetable.py) on the entire ordinary event. Make one change to the calculation. Use [the packed-pair column price](../l3/pairprice.md) in the image comparison and recompute each fresh and residual image charge, mixed response norm, opening majorant and phase estimate with the new price. The columns with at least three active images use [spectrum3](../l3/spectrum3.md) on the same tilts and the same excluded high-frequency event. All other columns use the old unconditional bound with the padding comparison in [prefixprice.py](../l3/prefixprice.py), checked again against the packed-pair price. The residual parameter choice still reads only the prospective donor masks. No extra residual exception is needed. Use [divisor](divisor.md) with its original calculation on exceptional endpoints. There is no need to intersect with a restriction on the norm there.

The integer lower bounds on the ordinary exponent before the grade probability are as follows.

    grade       12  26  35  45  55  70  80  90 100 110 120 140 150
    exponent   145 133 127 117 106  90  77  67  59  50  42  30  26

For each row entry multiply two to the power minus that exponent by min(1,15·2⁻ᵇ) where b is the preceding grade, using b=0 at the start. Add 15·2⁻¹⁵⁰ for the remaining mask event and 2⁻³⁴³ for the extra low-digit exclusion, then multiply by four. Add the exceptional endpoint and earlier costs of divisor.existing, including the retry term. This gives less than .762·2⁻¹³⁷. The smaller-radius estimates in [nphasebound](nphasebound.md) need no addition here because this calculation already includes those cases.

Run [pairbound.py](pairbound.py) after [pairprice.py](../l3/pairprice.py) and the earlier checks of phasegain. The statements are written proofs with arithmetic checks. The support rule, first passing selection and serialized data are unchanged.
