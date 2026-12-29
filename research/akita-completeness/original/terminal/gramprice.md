# A single residual Gram cost in the L4 estimate

Use either Full version of cash4.md at the 705000 reference, retaining its admission, earlier comparison and opening or correction hypotheses. Use the real matrix G in millions on the same exterior, including the substituted 2400 T₂ means and the binary comparison. The following written reduction removes separate trace, Frobenius and operator assumptions. It needs no positivity of the shifted matrix. It does not prove the resulting earlier moment on every source. Run gramprice.py after cash4.py and its earlier checks. The energy term in the new moment admits the separate estimate of energyS.md on its family. The joint use of that estimate requires an appropriate Hölder weight or a stronger joint comparison.

## Moment interface

Let Π project onto the first six rows and P onto the first seven, Q=I−P. Write x for the fixed unit complex direction of rayproof.md at frequency one, with row entries proportional to

    (5/8,5/8,5/8,5/8,5/8,5/8,1.05,1,1,1,1,.53).

Let X project onto it and its conjugate as a real two-plane. Write

    a=1.4,    B=G−1.5Π,    R=B−aP−23X,
    J=‖R‖_F²+2‖PRQ‖_F²,     Y=.03 (2‖R‖²−300)₊,

where the final norm is the operator norm. One can use the simpler Y=.03(J−300)₊, since the eigenvalues of R come in conjugate pairs. Let μ be the top eigenvalue of B₊ as in cash4.md. Let E_Z,E_O,E_I be the physical energies of the 3072 actual Z₂ cells, 240 O₂ cells and 192 comparison binary cells respectively.

Choose (j₀,L)=(192,6.60) or (0,7.35). On the same earlier eligible subprobability as in cash4.md it suffices that

    log E 1_eligible exp(
       d(μ−23.2) + s (E_Z−10,000,000 + E_O−1,155,840)
       + sᵢ (E_I−21,504) + v(J−j₀) + Y ) ≤ L

for every **fixed** choice

    0≤d≤3,     0≤s≤7·10⁻⁶,     0≤sᵢ≤5.6·10⁻⁶,     0≤v≤.006665.

It suffices to check the sixteen corners by Hölder. The conclusion is the same joint E₄≥25033103 bound below exp(−92), including the common exp(−94) of cash4.md but apart from the externally charged comparison and eligibility failures. In the point calculation wordprice.md, the binary energy coefficient sᵢ may differ from s within these limits, since its calculation is separate. The reference 1,155,840 equals 172·30·224. The truncation Y and J retain all interactions including the actual O₂ cells. A bound on just their centered linear contribution does not imply this condition.

## The trace and Frobenius inequalities

Delete one leading conjugate pair from B₊, writing H for the residual. Let D=tr H, F²=tr H² and f=‖H‖. Put l=‖Px‖²=(6(5/8)²+1.05²)/7.72715. Then

    D ≤ tr G −1152 −2μ +2a + J/(4a),
    F² ≤ 2a(tr PG −1152 −46l) −896a² + J,
    2(f−a)₊² ≤ 2‖R‖² ≤ J.

For the first claim take the negative spectral projector W of B. Since B=aP+R+23X, put t=tr WP. As W is a projector, ‖PWP‖_F²+‖PWQ‖_F²=t. The first two blocks and their transpose contribute at most

    −at + √t (‖PRP‖_F²+4‖PRQ‖_F²)^(1/2)

to −tr W(aP+R). Also QRQ=QGQ−23QXQ has at most two negative eigenvalues. Its negative trace cost is ≤√2 ‖QRQ‖_F≤2a+‖QRQ‖_F²/(4a). Maximizing the first expression gives the bound on tr B₋, and D=tr B+tr B₋−2μ. For the other claims use interlacing after subtracting 23X. The positive eigenvalues of B beyond its first two are bounded by the corresponding ordered eigenvalues of (B−23X)₊. Hence f≤a+‖R‖ and F²≤‖B−23X‖_F². Expand the latter square around aP. The use of the full J in the second bound only enlarges it.

A complete shift sums the logical output weights to 224. Therefore

    tr G  = 224 (E_Z+E_O+E_I+2400·56)/10⁶,
    tr PG = 224 (E_Z+E_O+272·56)/10⁶.

## A Gaussian calculation for larger residual eigenvalues

Use the two-dimensional lattice and tangent of cash4.md for the leading pair only. At a finite lattice site choose t as there, T=.13, β=.2391+2/1230, p=.27/1.27. Fix an upper threshold g for f. Decompose H orthogonally into H₀ with eigenvalues ≤6, and H₁ with eigenvalues in (6,g]. Write q=(p+2/1230)t. Keep only steps with 2βtg<1, 12t≤2 and 12(.283+β)t<1.

Linearize exp(t cᵀH₁c) with an independent standard Gaussian using the actual H₁. Add this random linear form to the tangent base in the smooth4.md estimate and use heat.md only on H₀. The sum of the two bases is annihilated by H₀. Thus the gradient discount is unchanged, and their squared lengths add exactly by orthogonality. Gaussian integration now costs −log(1−2βtν)/2 for each eigenvalue ν of H₁. The trace and squared terms qD+bF² suffice, with

    b₀ = [p(1−3p)/2+(.2391−p)²]t²
          + [−log(1−w)−w]/72,          w=12·.283t,
    h(u)=(−log(1−2βtu)/2−q u)/u²,
    b=max(b₀,h(6),h(g)).

Indeed h is convex on [6,g] by its power series, which starts with (βt−q)/u with positive coefficient. Here b₀ and h are rounded up using rise and lg. Retain only b≤.0022. This procedure does not require identifying the large eigenspaces before the earlier observations. Heat and the tangent are applied at the frozen exterior.

The two inequalities give reference D,F² by setting μ=23.2, E_Z=10⁷, E_O=1,155,840, E_I=21,504 and J=j₀. The additional slopes are s=224(q+2ab)/10⁶, sᵢ=224q/10⁶, v=q/(4a)+b. With z the leading tangent coefficient of cash4.md (0≤z≤3), set d=max(0,z−2q). The reference gets the additional constant max(0,2q−z)·23.2 since μ≥0. These choices are available before any earlier observation for each site and g. The large-radius tail in cash4.md may use d=3 and the other slopes zero, since its bound is affine with slope three before taking a positive part.

## Summation

For each upper threshold g take the corresponding lower bound on the negative log price at the reference, before the additional slopes. This table includes the lattice normalization and its infinite tail. It works for both Full versions.

    g           17    18    19    20    22    24    26    28    30    35    40    45    50
    j₀=0     99.55 99.46 99.34 99.13 95.06 93.61 85.59 75.89 75.48 64.77 53.60 52.89 41.70
    j₀=192   98.80 98.69 98.54 98.30 94.18 92.59 84.80 75.26 74.82 64.23 53.19 52.41 41.39

On a tier with preceding endpoint g′ and f>g′, use the lower bound Y≥.03 (2(g′−a)²−300)₊. Use zero on the first tier. On f>50 use the trivial price 41<exp(5) with all slopes zero. For each term bound its earlier average by exp(L) times the exponential of the negative lower bound on Y, dropping the tier indicator. This uses no interchange between a minimum and expectation: the chosen step for the lattice site and tier is fixed by the reference optimization. Including the last tier, the total before exp(L) is below exp(−99.50) or exp(−98.75), respectively. Add the single common exceptional bound as above.

## Diagnostic

The [joint replay](cashreplay.md) checks the three deterministic Gram inequalities and the sixteen corner scores using [rayreplay.py](rayreplay.py). The 2240 fresh observations have mean J below 191.40 and maximum below 246.70. The larger tax vanishes on these records. This sample does not bound the tail.
