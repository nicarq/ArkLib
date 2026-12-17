# When can the high response plane fit in 850,000?

[Cross-term proof](rounding.md) · [reached and synthetic examples](controls.md) · [exact bounds](bounds.json) · [reproduction and limits](review.md)

The target is possible on a restricted event and false as a uniform tail claim over all reached histories in the ideal experiment. Both conclusions concern the [same 73,231-byte fp32 dense profile](../refs.md). All tests below are partitions of a probability space for analysis. They add no messages, sampling, verifications or prover rejection rules.

## A sufficient condition and a converse

Use the fixed [56-entry input family](../placement/argument.md#honest-inputs), the zero ordinary opening and the placement hypotheses of the [ten-row calculation](../row4/argument.md). These include each of the 306 single-block placements. Use direct folds, a single group and chunk, the pinned 30-variable schedule, the shared ideal scalar setup and fresh label law, and the earlier selection comparison. The root and signs are fixed before drawing setup. Index the root by L0. The point of the earlier setup proof is that one whole S3 row can be compared to independent digits even after accounting for reuse and compression.

Let $W$ be the weighted squared norm of the selected integer L3 response, and $U,H$ those of the low and high balanced base-32 digit planes entering L4. The following are upper bounds on the **joint probability** of selecting a response and the stated two inequalities. They include all 4,096 potential L3 attempts.

| Raw response energy | Exceptional high-plane outcome | Joint upper bound |
|---|---|---:|
| $W\le752500000$ | $H>849905$ | $2^{-182}$ |
| $W\le1100000000$ | $H>1208659$ | $2^{-182}$ |
| $W\ge996000000$ | $H\le850000$ | $2^{-182}$ |

These are separate results. The risk that $H>850000$ on the full family can still be as large as the mass of selected histories with $W>752500000$ plus the first error. The third line is a lower bound on the mass of $H>850000$ after subtracting its error from the selected mass of $W\ge996000000$. None licenses division by the mass of a rare class. Neither the intermediate raw-energy range nor the distribution of $W$ has been resolved.

With $U\le11000000$, triangle inequality alone covers $W$ through 685,702,273 at the requested cap. The [new argument](rounding.md) tolerates 66,797,727 more by estimating the signed rounding cross term. At the previous raw ceiling of 1.1 billion it improves the earlier high allowance of 1,300,000 by 91,341. It never assumes that the integer response follows a Gaussian law.

For a test before seeing signs, take the 372 signed-shift columns for the actual S3 and a given tuple of supports. In their weighted Gram matrix let $D_0$ be the trace and $B_0$ the off-diagonal part. Let $F\ge\|B_0\|_F$ and $L_\pm\ge\max(0,\lambda_{\max}(\pm B_0))$. In each upper result one can replace $W\le W_0$ by $D_0+25F+300L_+\le W_0$. In the converse one can replace $W\ge996000000$ by $D_0-25F-300L_-\ge996000000$. Apply the [Rademacher comparison](../joint/argument.md) to $B_0$ or $-B_0$. The cost $4096e^{-150}$ fits inside the displayed bound each time. Failed tests are outside that event.

## Consequence for the ten-row budget

With a rounded high allowance of 850,000 the remaining allowance is
$$
 24950000-21940000-850000-49152=2110848.
$$
This exceeds the comparison mean of 2,074,464 for rows 1 and 2 by 36,384. At the actual cutoff 849,905 the slack is 36,479. A mean is insufficient for a tail bound. If the [remaining moment condition](../nine/eight.md#an-explicit-sufficient-condition) with $c=1,\ell=0$ for all 18 terms and 190 cases and the [L4 correlation and sampler conditions](../single/admission.md) hold, the [ten-row sensitivity calculation](../row4/bounds.json) and the new high allowance give
$$
 (70765/10^6)\,2^{-170}+2^{-182}<2^{-173}.
$$
This includes the old retry allowances and retains the new raw test or raw-energy restriction. It does not establish the remaining moment condition, control the mass outside the raw test, or establish end-to-end completeness.

## An honest obstruction and how to handle it

A [different fixed root with 14 entries](controls.md) and a possible ideal setup reach a prefix where every L3 tuple fits the encoding, yet the chance the high plane exceeds 850,000 is above $2^{-74}$ over fresh L3 challenges. This particular setup prescription itself has probability below $2^{-48090}$. The counterexample invalidates a uniform $2^{-170}$ high-plane tail over every history. It gives no significant average lower bound on protocol failure. The high threshold is an internal allowance in this analysis.

For the same prefix the two planes together cost at most 5,558,336 for every L3 tuple. The [broader dictionary class](controls.md#a-larger-class-with-setup-reuse-and-row-collisions) permits even overlapping dense rows, arbitrary choices from fixed lists and six arbitrary sparse contributions. It gives total L4 input energy at most 24,120,960 off a setup exception and joint L4 exhaustion probability below $2^{-170}$ under the stated assumptions. This argument does not need the 56-entry placement comparison. The separate [synthetic Walsh array](controls.md#separate-synthetic-control-against-the-old-raw-test) tests the old Gram premise alone. Its reachability is unknown.

The next mathematical target is the law of $W$ across actual earlier histories, together with $U+H$ and the remaining image and partial-opening energies on the large-$W$ part. A uniform high-plane cap alone would discard some inexpensive honest histories. General roots, the two remaining rows and the later folds are still open.
