# Widening the cohorts without a prefix lift

Use the paired trace statement of pairedtrace.md on the unchanged experiment with arbitrary request and returned proposal. The following bounds on (L₀+L₁)/2 require only the N marginal T₂ lists and the stated larger native rank deficiency δ. In particular no rank test on any specific prefix, fixed multiplier or tail is used for the other trace terms.

| Hypothesis | N=7 | N=13 | N=17 |
|---|---:|---:|---:|
| δ≤7 | 12.29 | 12.76 | 13.24 |
| δ≤14 | 13.28 | | |

Use quarterpair.py with the checks in halfpair.md and generaltrace.md. The price outside the good measure is unchanged. At δ≤14 this uses exactly the W bound of generaltrace.md at m=1. Optimize the two branches separately. Use bin ranges through 20 and then through 100, with weights (.74,.26),(.58,.42) for the center, (.60,.28),(.56,.40) for the second branch.

At δ≤7 use the bin and branch weights of halfpair.md, but split the W comparison into six intervals. In order these are

    [0,64), [64,320), [320,576), [576,704), [704,960), [960,1024).

Always retain the five D masks on rows 24 through 28. On the first interval also retain row 29. On the final three also retain row 23. Every retained row on its interval uses at most two T₁ products from 65 through 108. The choices of T₁ products are disjoint across retained rows on a given interval.

Split the five or six masks into lists of at most three each. On the interval [576,704) instead put row 23 in a list by itself with the single product 65, and all other five in the second list with one product each. Each list separately has a joint marginal grid by the kernel argument in generaltrace.md. Indeed at product 65 the test uses at most 12 touched native rows, with 11 whole products in the new position. In any other list use at most six products, hence at most 150 touched rows, and 22 whole products in the new position. The other products' touched sets do not meet any of these whole ones even if two successive touched sets share an endpoint. The rank tests per sign are covered by

    2·32767(11−7) ≥ 6144·12 + 512,
    2·32767(22−7) ≥ 6144·155 + 512.

Use the common good submeasure and apply Cauchy between lists to the absolute mask characteristics on each Fourier tuple. As in generaltrace.md the two squared-characteristic estimates use only their respective lists. They yield the same auxiliary power as a single joint comparison. Applying Hölder with weights n/1024 for each interval of length n, exactly as in halfpair.md, gives the quarter formula in the script. The two length-64 intervals both have six retained masks and are charged separately. All previous selection and grid costs fit in the same .013 allowance.
