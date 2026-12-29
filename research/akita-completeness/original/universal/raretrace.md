# The paired trace on a small set of L1 points

Use the original fp32 process and the exterior with 62 high products as in [pairedtrace.md](pairedtrace.md). Assume δ≤14 and the N marginal T₂ comparisons in that note. Here the chosen set of products may depend only on the fixed request, query and returned root proposal. For each returned root proposal choose a subset of independent L1 points of probability ≤p, with p≥2⁻¹⁰³ a common upper bound. This choice must not see setup, L1 masks or later challenges. Restrict to these paths and divide the submeasure by **p**, even when the actual set is smaller or empty. Then on the same earlier good indicators

| N at most | Upper bound on (L₀+L₁)/2 for this measure |
|---:|---:|
| 7 | 17.8 |
| 13 | 19.4 |
| 17 | 20.2 |
| 23 | 21.4 |
| 37 | 23.6 |

The moment exponents are .096(aᵢ−1090) with the original 1090, and the logs are natural. The estimates concern the trace only. Earlier rank or energy exceptions on the unscaled paths must be paid once before this use. No conditional image law given the point set is necessary.

Fix the root proposal, and repeat [generaltrace.md](generaltrace.md) on the restricted and scaled measure. Before the independent L1 point, the marginal is bounded by the prior. Thus all the early energy arguments that involve only X₁ and the prospective L1 response still apply. In the early C bins use the deterministic opening cap 3520·14336 in place of the original independent opening estimate. In particular the two lower planes in genc.grid use exactly the old Fourier estimate, with the opening term removed. The high estimate, union over these two tails and ceiling in the last bin are unchanged. This gives early_caps in [raretrace.py](raretrace.py).

The two-list estimate for W uses only a marginal on T₁[66:109], fixed by the setup and root data. At fixed X₂, the L2 masks and L2 point are still prospective and fresh. The C mask integration, D Schur bound and bin masses of [schurtrace.md](schurtrace.md) are valid with the indicated restrictions in place. The D caps are required only as original indicators. Use the δ≤14 choice there as updated in generaltrace.md. For the image term only, discard the point set and use the unscaled marginal list estimates. Its log charge inside the Hölder factor is now at most images(2s/u,N)+72 since 1/p≤2¹⁰³<exp(72). There is no such charge in the other branch. Apply the weights in the checker, with the first interval through bin 20. Average the two log estimates after summing the intervals in each branch. Every upper bound is uniform over the retained root choices. The normalized restriction therefore works with their original weights as well.
