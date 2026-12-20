# Zero remaining rank in the six windows

Keep the [ideal fixed-input experiment](../reverse/README.md#tests-before-observing-the-target). In each window the active target entries may absorb every direction of the nine products. Earlier T0 images can still vary on the original tape. We count the independent image labels that would have to fit in the actual rows of this window. The count uses all masks including the outer cuts.

A failure of these comparisons on the good set requires eight or nine live products and at least one interior varying before fixing the target. On **both** large signs the earlier interior ranks must be at most $h-3$, where h counts live interiors. [The next count](../projections/minimum.md) narrows this to nine live products. Each conclusion includes the earlier activation and projection exceptions.

## Proof order

| Question | Argument |
|---|---|
| Can the endpoints vary after the interior images are held? | [Only expose the endpoint entries](endpoint.md), then [count six rows](six.md). |
| Can the observations differ on the two signs? | [Separate half projections](halves.md) and [one-sign T0 projection](one_sign.md) lead to [the seven-row test](seven.md). |
| How expensive is one missing pivot? | Use [simultaneous equations](cube_forward.md), [the restricted Fourier norm](factor.md) and the sharper [one-pivot thresholds](interior_projection.md#one-missing-pivot). |
| What if the products are affine copies? | Use [the local offset law](monomial_graph.md) and [two groups](two_groups.md) before selection. |
| What if each interior is free on one sign? | Exclude [full interior projection](interior_projection.md) and [full sign rank](full_sign.md). |
| Can lifts share the original setup? | Differentiate the [actual three lifts](disjoint_lifts.md). [Two lifts](two_lifts.md) also force a row into a smaller space. |
| How many relations remain? | Exclude [one dependence](two_short.md). [Two dependencies](thin.md) require another projected interior, and [the last cases](three_short.md) are excluded. |

Run `bash deficient/check.sh` from the research directory. It checks the actual packing on both signs, compares 19 local logs including the [independent Fourier check](factor_verify.py). [Independent layout controls](layout_controls.py) reconstruct the grid from physical addresses, compute the counts by a second recurrence and read crossing choices in reverse order. The [single-endpoint estimate](../modulation/one.md) and [cube bounds](../interiors/cubes.md) have separate replays. The probability arguments are written proofs with finite arithmetic checks.
