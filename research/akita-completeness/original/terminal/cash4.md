# A single integrated L4 condition with a paid L2 projection

Use the Full comparison of dualcert.md and shiftcert.md with the standard Δ=1.5Π. Keep L3 admission at least 1/40, the T₂ and binary comparisons and all earlier comparison requirements of the chosen opening version. There are no matrix or empirical shape cutoffs in the following moment. In particular the ordinary Full version requires no X₂ donor or earlier setup rank beyond those needed for the stipulated later comparisons. The remaining moment is **not yet proved** for arbitrary requests.

## Statement

Use the same frozen exterior subprobability as in incidence4.md with W=1. This retains the reached, selected L2 source on the original setup and uses the stipulated independent binary grid before the fresh L3 point and masks. Use μ for the top eigenvalue of G′=B₊, where B=G−Δ as in shiftcert.md. Delete a conjugate top plane to get H and set f=‖H‖, D=tr H and F²=tr H². Equivalently these are the largest positive eigenvalue, next positive eigenvalue after the leading two, and first and second sums of the remaining positive eigenvalues, using zero for missing entries. Let b(f) have the following upper endpoint convention.

    f at most        8   10   11   12   14   17   21   26   larger
    b(f)             0   .2    4   14   24   35   46   58      104

For any fixed request choose a real linear functional of the L2 masks with coefficients w determined before those masks are selected. Write ℓ=⟨w,c₂⟩ for its value on the selected masks and v=.2625‖w‖². The choice may depend on the actual X₂. Use zero on paths without the indicated data. Set

    S = b(f) + .025(D−1350)₊ + .0022(F²−2200)₊,
    J = S + 3(μ−23.2−ℓ) + 6.75v,
    R_a = min(exp(104), exp(S) + exp(3J−2a)/3).

Here all logs are natural. Use one of the following choices fixed in advance.

    a       required E[1_eligible R_a] bound      ordinary Full U+C₃ cutoff
    4                       25                            730000
    5                       80                            720000
    6                      640                            705000

For Full with the earlier donor use the identical table of moments and C₃≤0 with its earlier comparison instead of any U cutoff. Eligibility in the average may retain the original **earlier** tests measurable in the exterior. It may not retain a restriction on the later opening point, setup readings not preserved by the comparison or later proposal table. A cutoff in the last column is used as an intersection in the final probability, not in this moment. If the chosen inequality holds, the corresponding joint event of reaching X₄ and E₄≥25033103 under the indicated premises has probability below exp(−92), apart from earlier comparison exceptions. The calculation is in cash4.py after smooth4.py and the earlier checks.

## A useful choice of w

Let ω=exp(πi/128), m the packed logical −1/2 vector, and d²=6·(5/8)²+1.05²+4+.53². For one unreduced L2 integer response cell z_k use the complex evaluation of its real packing, denoted by Pz_k(ω). Define

    ℓ = [3.5·(5/8)·(4·5/8+1.05+4+.53·272/512)/(256·10⁶·d²)]
            Re(conj(m(ω)) Σ_{k=0}^{1023} Pz_k(ω)).

This is an exact linear statistic because the raw response is linear in the prospective masks before taking digits. One may obtain its coefficients by substituting the unit coefficient vectors of the 30 masks. Equivalently sum the 1024 cells in each X₂ row first and take the 128 signed cyclic shifts of that sum. The factor is motivated by the first-mode direction of rayproof.md and the contribution z/256 to the high plane. The proof does not depend on the quality of this approximation, nor on an upper bound for v. Unlike that earlier argument it does not fix or vary donor cells.

## Spectral envelope

Use smooth4.md with m=.2391 (here a scalar), β=m+2/1230 and activity .27. Keep T=.13, the rounded t,L pairs of shiftcert.md and lattice radius R=‖z‖²/2. Take K=23.2. For f≤26 use the first enclosing f tier with upper limit f₀. Allow only steps with 2tf₀≤2 and w₀+2βtf₀<1 where w₀=2t·.283 f₀. This gives the gradient discount as in plane4.md. With p=.27/1.27 the coefficients on D,F² are bounded respectively by

    (p+2/1230)t ≤ .025,
    [p(1−3p)/2+(m−p)²]t² + [−log(1−w₀)−w₀]/(2f₀²) ≤ .0022.

The latter follows by the power series for the compensated determinant. Thus at every site one can replace D,F² by 1350,2200 and add the two positive-part expenses in S.

Choose a nominal eigenvalue λ≥K in the tangent argument of rayproof.md. Put h=1/(1+2βλ(T−t)). The remaining site-dependent term is

    −R(1−2βTλh) + θ(μ−λ),      θ=2βTRh².

The checker takes λ to be the larger of K and (y−1)/(2β(T−t)), where y rounds √(2βTR/3) upwards. Then θ≤3. Replace μ by K in the displayed formula and add 3(μ−K)₊ uniformly. This applies even for μ>λ. For R≤420 the checker takes the minimum over the allowed steps at each site.

On R>420 use the trivial price 41 at t=0 and β=.2625 in that same formula. Put c=3/(2βT) and choose λ so that 1+2βTλ=√(R/c), allowed since R>420. Then θ=3. The price before the common eigenvalue expense is at most

    41 exp(−2√(cR)+3K+c) ≤ 41 exp(−130−√R).

At z=(2i,2j) we have √R≥|i|+|j|, so the residual lattice sum is below 64 by two geometric series. There is no cutoff on μ.

After the lattice normalization and the tail, the price in each tier is below exp(−99+b(f)) at reference D,F²,K. Beyond 26 use the trivial bound 41≤exp(5). Hence the complete main price at the fixed exterior is at most

    exp(−99) min(exp(104), exp(S+3(μ−K)₊)),

at the reference opening level. This clip uses the same bounded conditional estimate as incidence4.md. An ordinary opening excess δ above 705000 costs a further exp(.000108δ). The earlier-donor version has no such factor. As in dualcert.md, exceptional masses are outside these estimates.

## Integration on the original selected law

Let A=exp(3ℓ−6.75v). At fixed X₂ the subgaussian mask lemma of ../l3/shape.md gives E A^(3/2)≤1 for a prospective mask tuple, because (4.5)²/2=10.125. At first passing selection the joint expectation is at most 1.01 by ../../carry/argument.md. The linear functional is fixed before the proposal. Any eligibility restrictions can be dropped for this expectation, and the binary comparison integrates to one. No claim of a subgaussian law after conditioning is needed.

Pointwise the unclipped factor is at most exp(S)+A exp(J). Young's inequality bounds its clipped version by

    (2/3) exp(a) A^(3/2) + R_a.

Indeed min(M,u+v)≤u+min(M,v) for nonnegative u,v. Consequently in a row of the table with bound d and opening excess δ the total including common exceptions is at most

    exp(−99+.000108δ) [(2/3)·1.01 exp(a) + d] + exp(−94).

The checker bounds all three below exp(−92). This conclusion concerns an average over the earlier source and the selected proposal for each fixed request. Averaging across different requests or substituting sample frequencies would not prove the hypothesis.
