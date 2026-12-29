# L4 with any number of large eigenvalues

Use either Full comparison of [dualcert.md](dualcert.md), including its L3 admission at least 1/40, T₂ and binary comparisons, earlier exceptions and either U+C₃≤705000 or its earlier-donor alternative with C₃≤0. Use the exterior and symbols from [gramprice.md](gramprice.md). In particular X is the real rank-two projector of [rayproof.md](rayproof.md), Π projects onto six rows, P onto seven, Q=I−P, a=1.4, B=G−1.5Π, μ the largest eigenvalue of B₊, and

    R=B−23X−aP,     J=‖R‖_F²+2‖PRQ‖_F².

The following moment condition suffices at each fixed request. It drops the positive-part tax on the operator norm in gramprice.md. It does not prove that the earlier law meets the condition.

## Sufficient moment on the earlier law

On the same eligible subprobability require

    log E 1_eligible exp(
        d(μ−23.2)+s(E_Z−10,000,000+E_O−1,155,840)
        + sᵢ(E_I−21,504)+.0058(J−192)) ≤ 6.25

for d∈{0,3}, s∈{0,5.91·10⁻⁶}, sᵢ∈{0,4.58·10⁻⁶}. These are eight expectations, each with parameters fixed before any observation. Hölder gives the intervening values. Then the joint E₄≥25033103 mass under these hypotheses is below exp(−92) including the common exp(−94) but apart from the usual earlier comparisons and exceptions. The spectral argument does not require a particular input family. Obtaining the hypotheses on all inputs is a separate problem.

The proof has two parts. A matrix inequality gives credit in J for every large eigenvalue after the first conjugate pair. A single radial integral bounds all the resulting cases on the earlier law. In particular the proof takes no maximum over slopes inside an expectation on that law. Run [radial.py](radial.py) after the dependencies of gramprice.py. [Radial.lean](../Radial.lean) verifies the matrix entry inequalities under explicit row hypotheses and the resulting scalar accounting. The interlacing, projection identities, integrations and the application to the protocol below are written arguments.

## Matrix estimate

Write C=B−23X, Z=(C−aI)₊, W for the negative spectral projection of C and S=Z−2aW. Then

    4a tr B₋ + ‖Z‖_F² ≤ J+8a².

Indeed tr B₋≤tr C₋ by the eigenvalue ordering. Work in a real orthonormal basis adapted to P and diagonalize QRQ on Q. On Q this diagonal has at most two negative entries because QRQ=QGQ−23QXQ and G is positive semidefinite. For each P row, apply 2xy≤x²+y² with x=Sᵢⱼ and y=Rᵢⱼ on P columns and 2Rᵢⱼ on Q columns. This counts both orientations of every cross term. On Q diagonal entries use

    2(Zᵢᵢ−2aWᵢᵢ)Rᵢᵢ ≤ Zᵢᵢ²+Rᵢᵢ²+4a²·1{Rᵢᵢ<0}

by Zᵢᵢ≥0 and 0≤Wᵢᵢ≤1. Since ZW=0 and W is a projector, the squared norm of row i of S is (Z²)ᵢᵢ+4a²Wᵢᵢ. Consequently

    2 tr(SR) ≤ J+‖Z‖_F²+4a² tr(PW)+8a².

In the same basis the diagonal of SR=SC−aSP is that of Z²+2aC₋+2a²PW plus the nonnegative diagonal of aQZ. Combining the two expressions proves the estimate. These are exactly the row hypotheses of joint_gram with y the diagonal of C₋.

Set g=20, c=2(g−a)². Take the leading plane of B₊, even if μ≤g, and all additional planes with eigenvalue >g. The even multiplicities follow from the order-four spacing of the physical weights and the conjugate odd roots as in dualcert.md. Let m count the additional planes. Subtract all 1+m planes from B₊ to obtain H with norm ≤g. Removing the rank-two 23X from B gives by interlacing

    ‖Z‖_F² ≥ c m,          ‖H‖_F²+2g²m ≤ ‖C‖_F².

More directly J≥c m since C=aP+R≤aI+R implies ‖Z‖_F²≤‖R‖_F². For D=tr H, F²=tr H² this proves

    D ≤ tr G−1152−2μ+2a+(J−c m)/(4a)−2g m,
    F² ≤ 2a(tr PG−1152−46 tr(PX)/2)−896a²+J−2g²m.

The second line expands C=aP+R. tr(PX)/2=(6·.625²+1.05²)/7.72715. These bounds retain the actual exterior even when the leading plane differs from X. Use the two trace evaluations in gramprice.md. Denote their reference values in these upper bounds for D and F² by D*,F*² at the stated energy centers, μ=K=23.2, J=192, m=0.

## One Gaussian variable per real direction

Write B₊=LLᵀ+H with L containing the selected orthogonal eigenvectors times their square roots. With x the prospective L3 mask tuple, put y=Lᵀx. For T=.097 and an independent standard Gaussian z in dimension 2+2m insert the identity

    E_z exp(√(2T) zᵀy−T‖y‖²)=1.

The later integral has every bound of dualcert.md at step j=40,42,…,102, with the common exceptions already removed. The calculations there are made separately at each rational step by rate, including the opening, clipping and sign checks. Round t upward to a millionth and reduce the reference negative log price by .000603, calling the result Lⱼ. This is valid by G≥0. The shift from G to B₊ gives a constant −324t. All shifts here are for analysis alone.

Put r=‖z‖²/2. At a fixed radius choose one step and a scalar l. Complete the square in y, using t<T, to get

    √(2T) zᵀy−(T−t)‖y‖² ≤ √(2T) l zᵀy + rT(1−l)²/(T−t).

The linear coefficient on x is annihilated by H and has squared norm at most 4Tμr l². The heat calculation of gramprice.md with cutoff 6, maximum remaining eigenvalue g and p=.27/1.27, β=.2391+2/1230 now costs

    adj(.27) + qD+bF² + uμ,         u=2βTr l²,     q=(p+2/1230)t.

Neither the heat gradient discount nor the Gaussian estimate for eigenvalues between 6 and g uses the dimension of the removed space. The checker takes the same b as in gramprice.md rounded upward and verifies its domain. Put v=q/(4a)+b and V=.0058. Since v≤V and J≥c m, the matrix estimate gives

    qD+bF² ≤ qD*+bF*²−2q(μ−K)
        + s(E_Z−10,000,000+E_O−1,155,840)+sᵢ(E_I−21,504)
        + V(J−192)+(V−v)192−m δ,
    s=224(q+2ab)/10⁶,   sᵢ=224q/10⁶,   δ=Vc+2qg+b(2g²−c).

This is extra_plane_price applied before centering. In uμ−2q(μ−K) use the upper bound d(μ−K)+K max(u,2q) with d=max(0,u−2q). The radial density is exp(−r)rᵐ/m!. For m≤26, after removing the stated moment by its fixed slopes, the common remaining bound to integrate in r is

    exp(cost−r+rT(1−l)²/(T−t)+K max(u,2q)) · max_{0≤h≤26} (r exp(−δ))ʰ/h!,
    cost=adj(.27)+qD*+bF*²−Lⱼ−324t+(V−v)192.

One may condition on the exterior for the auxiliary identity, using the dimension dictated by that exterior. After changing to the single radial integration variable the bound applies to every exterior at each r with the same slopes. This explains the maximum over h and avoids summing the common moment 27 times.

## Integration and exceptional terms

Use half-unit intervals up to r=420. The floating routine propose only chooses j. All ensuing inequalities use rationals. On each interval use l=1/(1+2βK(T−t)) if u≤3 up to the right endpoint. Otherwise impose u=3 throughout by choosing l=√(3/(2βTr)). The latter intervals are away from zero. The first exponential in the common bound is convex in r on either type of interval. In the second case the only nonlinear term of the exponent is a negative multiple of √r. Use the trapezoid upper bound for that exponential and the right endpoint for the increasing maximum. The checker rounds down the square root in the subtracted term.

Beyond 420, use the trivial cost 41 of dualcert.md, t=0 and the prospective proxy .2625 in place of β. Use l=√(c₀/r) with c₀=3/(2·.2625T), leaving the factor exp(3(μ−K)+V(J−192)) to the moment bound. Put r=420w². The polynomial factor after extracting exp(−Vcm) is at most exp(420 exp(−Vc)) w⁵², since m≤26 and w≥1. The Jacobian is 840w. Using w⁵³≤exp(53(w−1)), this part apart from the moment costs at most

    41·840 exp(192V+420 exp(−Vc)+3K+c₀−b₀)/(b₀−53),    b₀=2√(420c₀).

For m≥27 use J≥27c and the trivial price 41 directly, at most 41 exp(V(192−27c)) **times** the moment with d=s=sᵢ=0. The checker adds this coefficient to the two integrals before multiplying by the moment. Thus the total including the common exceptions is bounded by

    exp(−98.44+6.25)+exp(−94) < exp(−92).

This conclusion concerns the L4 energy step only. The eight earlier estimates, their comparison hypotheses and any excluded rank or admission events still require their own proofs.
