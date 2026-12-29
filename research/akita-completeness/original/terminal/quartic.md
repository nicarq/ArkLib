# Fourth moments in place of the two eigenplane tests

Keep the five-row comparison of terminal/noM.md and universal/allseed.md including the weak lift, earlier restrictions, external charges and p₃≥1/40. Use their C₀,C₁ and trace prices. The following sufficient tests use no eigensolver and are polynomial inequalities of degree at most four in each C separately, or degree at most eight in packed cells. Both branches of a maximum are permitted. They give the same joint L4 bound with negative log **91.14**, apart from the separately charged earlier exclusions. They leave the probability that these polynomial inequalities fail unbounded.

## Plane construction

Use the orthonormal complex Fourier coordinates of shapeinputs.py on 16 groups with 48 sites, conjugates implicit. In group 0 take the fixed unit vector u of rayproof.md. Its twelve entries in the first frequency are proportional to (.625 repeated six times,1.05,1,1,1,1,.53), and all others vanish. On each C independently put

    a=u*Cu, Q=I−uu*, w=QCu, R=QCQ, m=max(a,22),
    z=m u+w, v=z/‖z‖, λ=‖z‖²/m.

In all other groups keep R=C. On the first group,

    R+λvv*−C=(m−a)uu*+ww*/m ≥ 0.

Use v and its conjugate as a real plane P. Both the replacement and the plane are functions of the appropriate exterior. In particular no information from C₁ is used for C₀. The upper bound applies after rounding the original nonnegative raw quadratic and separating the two branches as in reflected.md. The plane may be clipped exactly as before using its own projection tests. No inequality reversing a signed integrand is used.

Let D_j=Q_j R Q_j restricted to mask row j, and let d_jk be its real diagonal at residue k modulo 4. These values repeat 32 times by the signed shift of four. Write b_j for their four-term mean. Use the following upper bounds with all traces over real coordinates, counting both conjugates.

    Quantity                                             C₀      C₁
    λ                                                  23.6      25
    tr R²                                               150    1100
    (tr R⁴/2)^(1/4)                                     3.8     5.8
    max |d_jk|                                           .1      .1
    max_j (tr D_j⁴/2)^(1/4)                             1.4     1.9
    31(∑ b_j+3√(∑_{j,k}(d_jk−b_j)²))                     −8      −5
    ‖Rv‖                                                .14     .20
    v*Rv                                                .02     .02
    max_j tr Q_j R² on rows 6:12                         22     185
    max_j ‖Q_j v‖² on rows 6:12                         .15     .18

For v reshaped into 12 rows of 4, let p_jk be the squared modulus of its unnormalized four-point FFT divided by 64. Keep the tests 12∑p_jk²≤.0013, max p_jk≤.003, ∑_j p_jk≥.015 separately at k=2,3, and total over these two k at most .032. These are the usual plane tests by the inverse transform and geometric sums over the 32 rotations. All denominators can be cleared with m and ‖z‖² positive. For the sixth test require a nonnegative right side before squaring. R is a fixed linear function of C.

Conjugate pairing gives the stated absolute operator caps from the fourth moments, also for D_j. Each max_k d_jk is at most b_j + √(3/4)‖d_j−b_j‖₂. Thus Cauchy over twelve rows gives the sixth bound as an upper bound on A in signed.md. We may take d=1.5,2 respectively. Apply signed.md with the following changes. The plane no longer annihilates R, so add the seventh bound to hp and the eighth to ell in geometry, by the triangle inequality on BZP and its compression. The other plane bounds, inclinations of marked rows, and Gaussian comparisons are unchanged. The marked two-row determinant only needs its spectral upper bound.

## A smaller cardinality correction

In envelope4.md let F(V)=exp(−V) I₀(V). Then V^.63 F(V) is increasing. Indeed put r=I₁/I₀ and a=.63. The series give I₀−I₂=2I₁/V and I₂≤V I₁/4 coefficientwise, so r≥4V/(8+V²). Through V=a²/(2a−1) this exceeds 1−a/V since the polynomial (a−V)(8+V²)+4V² decreases and remains positive at that endpoint. Thereafter r'=1−r²−r/V gives positive derivative for the difference at every possible zero, namely ((2a−1)V−a²)/V².

For y=cosh x and any activity h≤1/3 the ratio (1+hy)²/[y(1+h)²] is at most (9/y+6+y)/16. This is ≤1 at y≤9, including |x|≤2.8. On y>9 it is ≤(15+exp(|x|))/32. Through 4 use intervals of length .1, then use .04 exp(|x|). Since |x|−.08x²≤3.125 and .04 exp(3.125)<1, the ratio is ≤exp(.08 x²) throughout. Thus the same Jensen argument for 123 or 126 independent sites costs at most e=2·.63·.08/123 in place of 2/1230 for the extra Gaussian variance. Keep the old pinned factor 126/123. The ordinary projection clipping test still uses the older constant.

## Checking

With the original research directory as S, run

    PYTHONPATH="$S/terminal:$S/l3:$S/universal" python3 -B quartic.py
    PYTHONPATH="$S/terminal:$S/l3:$S/universal" VECLIB_MAXIMUM_THREADS=1 python3 -B quarticstats.py /absolute/path/to/paired/runs

The first checks the conditional price by the proof of signed.md and the scalar bounds above. Its result includes the 10⁻⁶ per-summand charge for allseed.md. Run the second command separately for each of the two sets of 63 nonzero records. In the second set, the first thresholds missed five statistics. On C₀ the largest λ was 23.508 against 23.5, the fourth-root bound 3.672 against 3.6, and ‖Rv‖ 0.133 against .13. On C₁ the corresponding row bound was 1.842 against 1.8 and the shift bound 1.914 against 1.9. The revised limits above cover both sets in floating point and reduce the proved conditional exponent from 91.34 to 91.14. Both sets influenced the revised limits. These records are correlated and use actual binary cells. Neither the diagnostic nor the arithmetic checks bound any input's failure probability for these new conditions.

## Exponential surcharge without any matrix tests

For each exterior C choose a surrogate T satisfying the displayed polynomial tests. Each choice must use only the observations available to C. This is always possible. One feasible point in real notation is T=22U−.03(I−U), with U the rank-two projector on u and its conjugate. Its R equals −.03(I−U), the scalar diagonal is constant on each row, A=−31·.03(12−1/64), and all plane tests hold by the fixed weights of u. Interpolation toward C can use any qualifying point. If C passes, take T=C.

For E=C−T put W=tr E², J=∑_j tr Ejj² and F=(tr E⁴/2)^(1/4)+max_j (tr Ejj⁴/2)^(1/4). A sufficient additive price in score units is

    G=.2625[(tr E+√(1536J))/2 + 2√(108W)+216F].

Indeed V=E+direct sum (−Ejj)₊ has positive diagonal blocks, tr V at most the first term in brackets by Cauchy on the block eigenvalues, tr V²≤W and absolute operator norm at most F by conjugate pairing. The rowschur.md row comparison at zero field and the unconditional mask proxy .2625 give the Gaussian determinant for V, valid for 0<2·.2625·tF<1. Bounding the log series above first order by (.2625t)²W/(1−2·.2625tF), and using .2625t=√108/(√W+2√108 F), gives Pr[xᵀE x>G]≤exp(−108). For W=0 take G=0. This test needs no mark restrictions and is applied with the plane clips on the prospective sign tuple. Take its retained marginal through M only where the chosen E is measurable. Pay two additional union terms of 40 exp(−108) on the bounded event.

For the often useful T=C−bU the simpler G=51 max(b,0) works by the fixed projection clip. The minimum of alternatives may be used by choosing one before drawing signs. In each branch the resulting sign price is at most the corresponding table price plus t G_i. As in pairedshape.md one can transfer the first price across the paired square. Equivalently retain the new G_i on each trace comparison, with the same total weights and no independence assumed. For the asymmetric M split place G₀ on every center factor and G₁ on the exterior factor. A proof must include these surcharges at the earlier comparisons that retain them, including the signed allseed step. The earlier scalar estimates alone do not prove this. Thus the conditional polynomial test is also a reduction to a weighted earlier moment with no operator cutoff.
