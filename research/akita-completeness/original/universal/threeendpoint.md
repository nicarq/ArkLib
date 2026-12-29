# Removing the fresh L2 point from the three-column test

Fix the original request and query before setup. Use S for passage at the three original fresh attempts, with their original subprobability weights. No normalization by a success probability occurs. All cells, query coordinates, proposals, masks and rank choices in this note are those of the unchanged experiment. The new tests are for the proof.

**What this removes.** Neither remaining integral uses the L2 point or any realized L2 opening value. Both are positive sums on at most three distinct physical columns. An individual comparison can include two or three columns of the same tile. The argument allows arbitrary dependence among the eight opening planes, among all 30 opening rows and between the prepoint observations and the rest of the setup. It applies for every input and prefix. The chosen rank tests affect a prepoint centering number. No assumption that they succeed is required. For rows 16 through 28 the ordinary price is available outside a prior mass below 2⁻¹⁵¹ at every input.

**What remains.** A joint bound on the displayed prepoint score under the actual law of the setup, X₂ and L2 mask is open. In particular this note does not prove the third field of [Stock.TierEstimates](../TierBudget.lean). For nonraw rows, the frequency of needing centers above 5320 remains unknown. The reference calculation at the end is a scale check. The low factor in it has a real-law estimate under the stated activity counts, but the comparison for the other factors is unpaid.

## The two prepoint scores

Use Stock.beforeOpening and Stock.conditional_endpoint in original/EndpointLaw.lean. At this stop S is known, and the ten K arguments of the L2 point are fresh and independent, with K of size Q = q⁴ and q = 2³²−99. Take the column energy Vⱼ, structural flag eⱼ and price Pⱼ from original/universal/rotationgain.md. Write Pⱼ(v) for that price at an integer energy v. Use single.txt even if the actual image vanishes when the pre-setup flag is zero. Write

    Iⱼ = 1{j < 80},     oⱼ = 1{j < 240},     Uⱼ = Vⱼ − Oⱼ,

where Oⱼ is the opening energy, zero for j ≥ 240. In original/StockFold.lean the opening cells are 3072 through 3311, so a tile z < 30 uses exactly row z of X₂ on its eight planes. Uⱼ is known at the stop, using 224 in place of the binary suffix on 80 ≤ j < 272. The binary suffix itself can depend on the point. Keep the two low, two middle and two high energies at the distinct cyclic addresses of original/columns.md. Compute the centering numbers bⱼ by the rule below.

For column j in [0,80), [80,240), [240,512), respectively use the two sets of weights

    u  = (48/25, 4/5, 4/5),
    u′ = (2773/1000, 156/125, 971/3400).

Both sum over the columns to 499.2. Put r = 1.0061, c = 1.15·2⁻⁴⁸¹ and form the prepoint factors

    Aⱼ = max(.178²², c r^(Uⱼ + bⱼ − 5320 Iⱼ + 1690 eⱼ)),
    Bⱼ = max(.42, Pⱼ(Uⱼ + 14336 oⱼ)/u′ⱼ)¹⁷.

For either weight vector v use the five classes of triad.md cut at 0,64,192,320,448,512 on 171j mod 512. Let wₗ be the weight of class l divided by 499.2 and qⱼ the normalized weight within it. Define

    J(v,F,C) = (5/4) ∑ₗ (wₗ/Fₗ) ∑distinct i,j,k in l (qᵢ Cᵢ)(qⱼ Cⱼ)(qₖ Cₖ).

The inner sum is ordered, without replacement and without a distinctness normalization. The F vectors in class order are these integers times 10⁻⁹.

| | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| F | 590156529 | 761300026 | 738009716 | 770371683 | 797085660 |
| F′ | 683720434 | 561743437 | 556175174 | 659740978 | 790544797 |

Let C be the prepoint event ∑ⱼ Pⱼ(Uⱼ + 14336 oⱼ) > 499.2. For any prepoint good event G, the fresh mass of S and p₃ < 1/40 is at most

    .00049 · 2⁻¹³⁶ + Pr_fresh[S, ¬G]
      + E_fresh [1_S 1_G min(1_C, 56000 J(u,F,A) + (640/Q) 1_C)].        (1)

One may replace the last integrand by the sum

    56000 J(u,F,A) + (640/Q) J(u′,F′,B).                                  (2)

Both inequalities hold with G the whole space. Thus a bound of .99151 · 2⁻¹³⁶ for the integral with either choice suffices then. More generally charge the complement of G once against this allowance. This uses the .992 transfer of original/DrawLaw.lean.

## The centering rule

Take bⱼ = 0 off the opening. In a row use the 16 banks of original/universal/rawsix.md, with weights wₜ equal to one for t divisible by four and two elsewhere. Each bank consists of a pair of K coordinates. They arise by multiaffine interpolation on ten variables, followed by the invertible expansion to eight physical words with indices t modulo 16. The packing energy identity in Stock.pack assigns the same weight to all eight words of this bank after decomposing the opening. The sum of bank weights is 28. For a set T of l=1,2,3 distinct banks and a plane d, let E_{T,d} be 28/l times the sum of the digit squares of its 8l words.

Choose nonnegative weights λ_T satisfying ∑_{T containing t} λ_T/|T| = wₜ/28. They sum to one. For example, take the four triples of three weight-one banks with weight 1/28 each and the four triples (4i+1,4i+2,4i+3) with weight 6/28 each. Or take all singletons with weights wₜ/28. In each row O_{8z+d} = ∑_T λ_T E_{T,d}. Different rows may use different choices at the prepoint stop.

Use one of the following options for each selected T. A minor here is a Jacobian minor of the 2l logical K outputs of these banks. Fix it before drawing the point. Nonzero evaluation at any witness suffices for nonzero polynomial.

| Banks in T | Sufficient condition | c_{T,d} |
|---:|---|---:|
| 3 | Nonzero six-column minor polynomial | 5320 |
| 2 | Nonzero four-column minor polynomial | 6125 |
| 1 | Nonzero two-column minor polynomial | 7690 |
| 1 | None | 9305 |
| 1, 2 or 3 | A known pointwise bound on E_{T,d} for each d | That bound, e.g. 0 on a zero group |

Use deterministic bounds in [0,14336]. Set

    b_{8z+d} = ceil(∑_T λ_T c_{T,d}).

Every choice can depend on the entire stop, including the mask and U. A triple without a certificate can always be split into its singleton banks with one third of its weight each. Consequently bⱼ ≤ 9305 is available at every input and prefix. The number is a center in (1). An individual opening plane can exceed it.

For all 13 raw rows use the fixed eight triples above. The six-axis argument of rawsix.md, through its first two charges only, permits using 5320 on every such nonzero row except for a total fresh prior mass below 2⁻¹⁵¹. With δ=16⁻⁴, ρ=2³²/q, the checked price is

    2⁻³¹⁸ + 104 ρ¹⁴⁴ (3δ¹⁰ + δ¹⁸ + δ¹⁶ + δ²⁴ + (δ+δ²)¹⁶).

This particular simplification uses no activity count. One can instead always compute b at the stop without spending that fee. Thus an entirely fixed schedule can use 5320 on rows 16 through 28 and 9305 on all the others, charging only that raw rank failure. It needs no observation of X₂ beyond the data used to form U. Further reductions in b can help at many prefixes.

## From the angular mean to the two triple sums

Define vⱼ = r^((Oⱼ−bⱼ)/37) on opening columns and 1 elsewhere. Let

    H = ∑ⱼ (uⱼ/499.2) vⱼ^(37/15).

At the first integer in each rounded price bin, including the last saturated bin, threeendpoint.py checks

    (Pⱼ(Vⱼ)/uⱼ)³⁷ ≤ max(.178²² r^(−14336), c r^(Vⱼ−5320 Iⱼ+1690 eⱼ)).

The lower bound vⱼ³⁷ ≥ r^(−14336) covers the first term. Hence Pⱼ(Vⱼ)/uⱼ ≤ Aⱼ^(1/37) vⱼ. By Hölder at exponents 37/22 and 37/15, the event ∑ Pⱼ(Vⱼ) > 499.2 implies

    ∑ⱼ (uⱼ/499.2) Aⱼ^(1/22) > H^(−15/22).

Here is the exact lower bound used twice. Given a floor f, a power m and zⱼ ≥ f, let M be the normalized mean on a class. Then the within-class ordered sum on three distinct columns of ∏ qⱼ zⱼ^m is at least Fₗ min(M,M³)^m. This is the individual-column induction in original/universal/triad.md. For reproducibility, with aᵢ the original qᵢ, W₁ = 1 minus the largest two weights, W₂ = 1 minus the largest weight, W₃ = 1, use for k=2,3

    hᵢ = aᵢ/(Wₖ−aᵢ),   γ = 1−maxᵢ hᵢ(d−1),
    Lₖ = min(Wₖ γ^(m(k−1)),
               min over i and y=d,1+(1−f)/hᵢ of k aᵢ [y(1−hᵢ(y−1))^(k−1)]^m).

Take Fₗ by rounding W₁ L₂ L₃ down. In the induction, if every ratio zᵢ/M is below d, deletion leaves mean at least γM and Jensen applies to the first draw. Otherwise retain all k placements of one exceptional ratio y≥d. Deletion leaves mean at least max(f,M(1−hᵢ(y−1))). The retained product relative to min(M,Mᵏ) after taking m-th roots is at least y max(f,1−hᵢ(y−1))^(k−1). The minimum occurs at one of the checked endpoints by log concavity before the switch and monotonicity thereafter. The one-column step is Jensen. Use (f,m)=(.178,22) with d=(1.20,1.22,1.21,1.22,1.17) for A, and (.42,17) with d=(1.25,1.35,1.35,1.38,1.23) for B.

For any L in (0,1], min(M,M³) ≥ L³ min(M/L,(M/L)³). The inequality min(x,x³)^m ≥ .8(1+2m(x−1)) follows from the two stationary-point checks of triad.md. Summing over classes gives J ≥ L^(3m) whenever the global mean of z is at least L. Apply this to A^(1/22) at L=min(1,H^(−15/22)) and to B^(1/17) at L=1. Consequently

    ∑ Pⱼ(Vⱼ) > 499.2  implies  J(u,F,A) max(1,H^45) ≥ 1 and C,
    1_C ≤ J(u′,F′,B).

## Integrating the shared endpoint

The total opening weight is θ = 22/39. For z < 30 put a_z = 8 u_{8z}/(499.2 θ), so ∑ a_z=1. On the first four options in the table define

    h_{z,T} = 1−θ + (θ/8) ∑_{d=0}^7 r^((E_{T,d}−c_{T,d})/15).

Use h_{z,T}=1 on a deterministic bound. The weighted arithmetic-geometric mean applied to the bank contributions shows H ≤ ∑_{z,T} a_z λ_T h_{z,T}. All h_{z,T} lie in [0,23].

At the fixed stop, label a term using a minor regular when that minor is nonzero at the point. For the 9305 option, a constant bank is always regular. For a nonconstant bank choose a variable such that the derivative of one of its logical coordinates in it is a nonzero polynomial. Label this term regular when that derivative is nonzero at the point. A deterministic term is always regular.

Let D be the weighted mass of singular terms, and G₀ the weighted sum of regular h values, with the original weights a_z λ_T. Then

    H ≤ G₀ + 23D,            E_point D ≤ 49/Q.

Indeed the degree-nine parts of all derivative columns are multiples of the same leading vector, so at most one can be used in a nonzero term of any determinant. The total degree is at most 9+5·8 = 49. Apply the polynomial zero count to each term and average. There is no union bound over supports and no assertion that only a few terms vanish at the same point.

For moments k=45,90 use the following grid expressions. In a row of this table take W_d to be the indicated weighted sum of independent uniform balanced digit squares plus the fixed allowance. All eight d are independent **on this grid**. Let Mₖ be the maximum of one and the five bounds

    factor · ρ^(number of words) E_grid [(1−θ+(θ/8)∑_d r^((W_d−center)/15))^k].

| Center | Weights | Fixed allowance | Factor |
|---:|---|---:|---:|
| 5320 | 24 equal to 28/3 | 0 | 6! |
| 6125 | 16 equal to 14 | 0 | 4! |
| 7690 | 8 equal to 28 | 0 | 2! |
| 9305 | 4 equal to 56 | 0 | 1 |
| 9305 | 28, 56, 56, 56 | 28·64 | 1 |

We have E_point G₀^k ≤ Mₖ. Jensen reduces the claim to one regular term raised to k, keeping its indicator. For a term using a minor fix the arguments outside its 2l selected axes. The map of the remaining arguments to 2l K outputs is multiaffine. Each target has at most (2l)! nonsingular preimages. Indeed multiply interpolants for the nonsingular roots by monomials of total degree at most s in the 2l output differences from the target. Lowest-degree terms at each root give independence since the differential is invertible. Individual degrees are at most s plus a fixed constant. Dividing the resulting dimension bound by binom(s+2l,2l) and taking s to infinity proves the claim. The resulting uniform comparison costs (2l)! on 2l K outputs or equivalently 8l physical words. Extending these to the 32-bit grid costs ρ^(8l). Each field word is extended once, even though all its planes enter both powers.

For the 9305 option, if the pair is constant, evaluate at a Boolean vertex. Stock.pack of the original short words is in [−16,16] on each physical coordinate. Thus the eight E_{T,d} are bounded by 14336,224,0,0,0,0,0,0, giving h ≤ 1 by the checker. This bound includes the padded and binary cells. Otherwise fix all coordinates except the chosen axis. Regularity is fixed by those coordinates, since the derivative omits the chosen axis. On the regular set the pair is uniform on an affine K line. Use the line split of original/universal/critical.md, section “Uniform K lines in one bank”. A nonspecial line permits a partition of the eight physical coordinates into two bases of four, each giving four independent uniform field words. On a special line there are three pairs of varying coordinates, a varying singleton and a fixed word. Choose one from each pair for the first basis and the other for the second, using the singleton in both. Both bases give uniform field words. The fixed word costs 64 per plane. In each case the vector of E_{T,d} is bounded coordinatewise by the average of the two vectors with the weights given in the last two rows of the table, according to the type of line. The function inside the moment is increasing and convex in this vector. Jensen therefore charges the average of the two bounds, using the same two bases throughout all eight planes. No independence of these bases is necessary. Their choice can depend on the fixed nine variables.

On H ≤ 7, the excess of H^45 over G₀^45 is at most 45·7^44·23D. On H > 7, either G₀ > 5.1 or D > (7−5.1)/23. Thus, conditionally at every stop,

    E_point [1{H≤7} max(1,H^45)] ≤ 1 + M₄₅ + 45·7^44·23·49/Q < 56000,
    Pr_point[H>7] ≤ M₉₀/5.1^90 + 23·49/((7−5.1)Q) < 640/Q.

The checker obtains 55054.992 and 602.879/Q as upward decimal summaries. Apply these to the implication above with J and C held fixed. The angular exception of rotationgain.md is paid only once in prior mass and is never inserted into a conditional estimate. This proves (1) and (2).

## Numerical scale under the real low estimates

In each class assume one of 4+4, 4+2 or 2+4 as in original/universal/triad.md and tiltedsource.md, separately for each fixed passing root proposal. Use the rank-good events and simultaneous low caps there. They are prepoint events. Write Lⱼ for the actual paired low energy and Yⱼ=Lⱼ−9632. For k distinct columns in a common class, the same Taylor comparison on that good submeasure gives these bounds.

| Base s | Upper bounds for E_fresh[1_S 1_G s^(∑Yⱼ)] at k = 1,2,3 |
|---|---|
| 1.0061 | 482, 231165, 111229648 |
| 1.0027 | 3.252, 10.567, 34.331 |

This is a marginal estimate only. To quantify what remains, write h_s for E s^W of one independent packed plane W with 32 weight-one and 96 weight-two letters. For the first comparison let

    b = max c r^(9632+1024+5320 o−5320 I+1690 e) h_r^(7+I−o−e).

Take the maximum over the actual types and structural flags. This benchmark centers each opening at 5320. For the second, at s=1.0027 take d to majorize (Pⱼ(v)/u′ⱼ)¹⁷ s^(−v) whenever Pⱼ(v)/u′ⱼ > .42, separately by type and structural flag, and set

    b′ = max d s^(9632+1024+14336 o) h_s^(7+I−o−e).

The script computes d by the same integer-bin check. Expand each max in the score by its upper bound as a sum. For either row let mₖ be the exact computed low upper bounds with m₀=1. The reference value of J for the first row is bounded by

    (5/4) ∑ₗ (wₗ/Fₗ) ∑_{k=0}³ binom(3,k) (.178²²)^(3−k) b^k mₖ.

The second uses the primed weights, .42¹⁷ and b′. Dropping distinctness in the outer sum of these numerical bounds costs at most the displayed mass one per class. The real low estimate was used only for distinct columns.

After multiplying by 56000 and 640/Q, the two values in units of 2⁻¹³⁶ are below .212471 and .072853. The angular fee, good-set fees and optional raw rank fee together cost less than .003675. Consequently an aggregate comparison of (2) to within a factor of 3.4 of this reference is sufficient. This would have to include any extra cost of bⱼ>5320, middle and high energies and all the dependent T₂ images. No such comparison or activity count is asserted for arbitrary requests. One can use the same formulas without activity assumptions by taking G to be the whole space and retaining the actual low factors in the integral.

## Replay

Run python3 -B threeendpoint.py. Use the dependencies of triad.py and tiltedsource.py. The checker uses rational arithmetic throughout the inequalities. For the 24-word grid at moment k, one digit d contributes r^(28d²k/45) and the plane also carries r^(−3·5320k/45). Enclose powers in both directions by rounding r^(1/45) and (1/r)^(1/45) upward at scale 2¹²⁸. Use repeated squaring and binomial convolution of nonnegative upper bounds at scale 2⁷⁶⁸ through all eight planes. Printed floating values are diagnostic. The comparison and angular estimates are mathematical arguments with numerical checks.
