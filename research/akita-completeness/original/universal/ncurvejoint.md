# All 512 translations with a global quadratic weight

Use the two assignments of ncurve.md and the common retained measure of nweighted.md for the indicated profile and assignment. Further restrict it by all local good weights of ncurve.md at joint cost below 2⁻¹⁵⁸ on bounded events, by summing 512·2⁻¹⁶⁸. The same restriction works for every slope and threshold listed below. There is no assertion on the exponentially weighted mass lost. Include L2 first-passing separately.

Run ncurvejoint.py with the same paths as ncurve.py, after nmid.py, ncurve.py, nweighted.py and ntilt.py. Each displayed entry upper bounds

    log₂ E 1_retained 2^(s Z) 1_{N>n}.

The first pricing column holds for any one fixed pair. The next two take N to be the maximum over all pairs or just those with high destination j<80. Profile 1 uses (4,1.5,.75) and profile 0 uses (1,1,1), with Z normalized by 10¹² exactly as in nweighted.md.

    profile     s       n       fixed     all 512    first 80 j
       1      100     12000    −19.62     −13.43       −15.92
       1      100     15000    −35.64     −29.70       −32.19
       1      100     16000    −41.20     −35.27       −37.74
       1      100     20000    −61.57     −55.69       −58.22
       0      200     12000    −16.75     −10.45       −12.95
       0      200     15000    −31.32     −25.29       −27.77
       0      200     16000    −36.40     −30.35       −32.81
       0      200     20000    −54.65     −48.56       −51.08
       1      150     12000    −13.43      −6.91        −9.41
       1      150     15000    −26.00     −19.77       −22.25
       1      150     16000    −30.33     −24.05       −26.52
       1      150     20000    −38.83     −29.85       −32.53

## Common integration

The earlier comparison, masks and prefix observations are as in ntilt.md. Use the same positive comparison and common weights, in particular imposing the likelihood truncations of nedge.md as weights on the original marginals. Each reduced estimate can drop every weight except those it uses. The D₁ rank test and other affine substitutions of ncurve.md are used only for bounding local test moments after dropping the other restrictions. These steps require no rank of the full F list. No global test is retained while substituting an individual marginal, and no comparison of the conditional laws given global success is made.

Take the random test maximum Y of ncurve.md at the actual endpoint knot, with the same fixed choice of slopes at each knot. Enlarge Y by taking its maximum with the two families

    1.01·2^q 1_{prior test I(q) fails},
    1.01·2^q 1_{endpoint test J(q) fails},

for integer q from −4 to 152. Use I(q) the even ceiling of q+10, J(q) the even ceiling of q+15 capped at 110. These tests are exactly those used by scales(idx,s,q+8,0,1). Call the enlarged maximum Y*. The prior tests have conditional mass ≤2^(-I(q)) at every fixed endpoint after dividing by the common density, since their unrestricted tests do not read the L1 point. For each distinct I use only the largest associated q. There are at most 79 such terms, adding at most 1.01·79·2⁻¹⁰. Thus at each fixed endpoint, omitting the latter family, the mean is ≤1.13. The latter family itself has expectation ≤.003 using at most 55 distinct nontrivial tests at cost 1.01·2⁻¹⁵ each under the unrestricted endpoint law. Its mean bound can be used against any deterministic maximum over knots. This is why the script charges 1.13 times the convex envelope plus .003 times the largest knot price, then the common density.

At 2^(lo/4)<Y*≤2^(hi/4), all three local ceilings are valid at hi. The two global tests at q=max(−4,ceil(hi/4)) must also hold. The factor 1.01 in the enlarged maximum removes any ambiguity at the upper endpoint. The script stops at some Q≤152 with valid global scales and treats intervals only up to 4Q. For higher Y* the retained mass is at most 2^(1−Q) by the preceding mean bound. Apply nweighted.md at each larger tabulated global slope t by Hölder to get the overflow

    2^((s U(t) − (t−s)(Q−1))/t),

where U(t) is the tabulated bit upper bound there. This term is included for every Q, including Q=152. There is no additional local truncation depending on n.

## Conditional tilted moment

At each upper interval endpoint fix the reached X₂ and use the prospective masks of ntilt.md. The proxy D in that calculation is now δ on the r−2+h local opening and H₀ mask rows, one on all others. There is no mask grade in this calculation. The scalar prefactor K^(r−2+h) from ncurve.md appears once, even in the combined global and directional exponential test. The global ceilings are unchanged since A D Aᵀ ≤ A Aᵀ and the trace, largest eigenvalue and positive trace excess are monotone under this order. In particular the global determinant price det is valid. For the determinant alone use D=I with no prefactor.

Before applying the resolvent, replace the local ceilings (t,v,l,x) by

    (t,v₀,l,x₀)=(t,ceil(δv),l,l+ceil(δ(x−l))).

Then use ntilt.md, with r₀ its upper resolvent ceiling, h₀ its lower-knot ceiling and w=W/(o−a), to pass to

    (h₀t, h₀v₀+(r₀−h₀) min(t+v₀,w x₀), h₀l, r₀x₀).

In particular the positive excess charge is added after the local rescaling. Round up as in ntilt.md, and use the minimum of one and the conditional moment estimates multiplied by their respective prefactors. Multiply by det. Divide this bound by the lower interval endpoint to price the ratio to Y*. The whole interval can be skipped whenever this ratio is covered. No monotonicity in the global index is required since Y*≤2^(hi/4) guarantees both tests directly at the chosen upper index. The remaining integrations were described above.
