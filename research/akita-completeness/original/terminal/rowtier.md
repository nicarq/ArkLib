# Larger leading plane in the direct split

Use rowschur.md with the updated trace bound at T=96. Require

    E 1_good exp(.096(a−1090)) ≤ exp(10.24).

Then replace λ≤23 by λ≤24.1. Use steps 102,78,74,76,74,70,66,60 through the eight classes in descending order, and grade-8 rates 37.5 and 31. Keep all other inequalities and Hölder parameters. The resulting negative logs are at least 93.25,92.67,97,99,102,106,110,110. The combined cost with endpoint and clip exceptions is below exp(−92.20). Run rowtier.py after rowschur.py.

## Integrated relaxation

Here is a common scalar relaxation for this table or the original one. Maintain the leading plane profile and its clip. In either calculation at each fixed exterior one may use a symmetric matrix V* in place of V satisfying V*≥R and having positive semidefinite diagonal blocks. Require the same trace, squared trace (tr (V*)² meaning the trace of the square), operator, marked block and marked plane requirements for V*, but replace the two D requirements by λmax(PᵀV*P)≤.107 and ‖V*P‖≤.16. These replace exactly the two uses of VP=DP. The general statement needs only λmax on the plane in the proof of rowschur.md, replacing the bound on ‖PᵀJP‖ by a bound on its maximum eigenvalue.

More generally permit V*+L≥R for any PSD L, paying on the same prospective tuple an extra

    c(L)=.2625(tr L + 2√110 ‖L‖_F + 220 ‖L‖op).

Indeed xᵀLx≤c(L) except on probability exp(−110) by plainprice.md. The choice must precede x and the bounded-event charge is 40 exp(−110) once. Intersect the common clip with this test. With λ₀ the applicable ceiling and β=.283, use the same trace comparison on

    a + 51(λ−λ₀)₊ + c(L)
      + β (tr V*−86)₊
      + b/.096 (tr((V*)²)−348)₊,

where b=[−log(1−2·.096·3.9β)−2·.096·3.9β]/(2·3.9²). This permits dropping the hard bounds on λ, tr V* and tr((V*)²). The determinant remainder coefficient divided by t is increasing on the full range t≤.096 by its series. All the other shape hypotheses still apply and this enlarged trace moment needs an actual proof. In particular no independence of the correction terms is used.
