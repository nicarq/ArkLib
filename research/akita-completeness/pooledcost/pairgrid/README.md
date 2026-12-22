# Thirty opening images left on a class of correlated inputs

Use the [fixed honest experiment](../../historymass/README.md#experiment) on the original [73,231-byte schedule](../../refs/schedule-catalog.tsv#L94). Keep all six radix-eight slots, shared addresses, guards, stops, first successes, masks, points and 4,096 L3 attempts. Write $H_3$ for reaching L3 and exhausting those attempts. The remaining unrestricted bound is open.

Assume every row of the 1,024 by 2,560 root matrix M is active. Assume also that deleting its first 640 columns drops its ranks over the two large fields by at most **two in sum**. This includes every such input of rank one in each field and also higher ranks. No condition on the ordinary products is required.

Take $R_{30}$ to be the sum of the [centered scores](../bridge/README.md#what-to-measure) in blocks 14, 15 and 29. On the reached L2 law,
$$
 \Pr[H_3,\ R_{30}\le .192600]\le .004 .
$$
For the full event either of the following integral bounds would suffice. They are open and do not require conditioning on reach.
$$
 \int(R_{30}-.100)_+\le .000368733,\qquad
 \int(R_{30}-.150)_+\le .000169633.
$$

[The local dimension estimate](rows.md) uses all native products and only the additional affine observations required in each block. It also proves the joint comparison for sets of four response images away from the suffix. [The projection test](projection.md) uses only upper bits of low digits after bounding real rank on the original integer digits. This removes the small-order Fourier terms. [The remaining spectrum](spectrum.md) uses one uniform native product at a time, with arbitrary dependence across mask rows. The [price calculation](price.md) pays for all 72 additional response images even when the widths depend on the tape.

The proof uses written probability arguments, finite arithmetic and the Lean lemmas [WindowSigns](../pool/modules/WindowSigns.lean) and [WindowMeans](../pool/modules/WindowMeans.lean) under their stated hypotheses. Run `bash pooledcost/check.sh --kernel` from the research root for the replay and type checks.
