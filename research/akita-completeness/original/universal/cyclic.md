# A tilted response square with all four copies of the repeated phases

Use the original law in Challenge.lean. This calculation prices the centered Rayleigh contribution of terminal/spreadH.md under the **periodic** comparison of universal/repeat.md. It uses only eleven distinct T₁ values to supply 43 interior T₁ readings. It permits arbitrary dependence of the three digits of a raw response. It is conditional on the comparison and on specified directional moments. The latter have no claimed price at five or six contributing masks. The finite check is cyclic.py.

Use each of the eleven 2048-word T₁ products once to make a grid of independent uniform radix-16 digits. Copy these digits at all occurrences of the same phase. Retain all other X₂ entries, translations and prospective L2 masks. This hypothesis means precisely a joint comparison for nonnegative tests, where any bad indicator depending on grid letters is removed once its implications have been used. It must precede conditioning on L2 passage. A comparison on just one physical row does not suffice.

At position k let Pₖ denote its marginal law. The digit roles and constants are those of terminal/spreadH.md. In particular C=5.25(5/8)²/7727150, roles d=0,1,2 are the low, middle, unrestricted high quotient, Yₖd their complex packed evaluations centered under Pₖ, and

    Δⱼ=√C ∑_{3k+d=j mod 512} Yₖd,      H₀=∑ⱼ |Δⱼ|².

A predetermined subset of k may be omitted by setting its Y and T to zero. This option does not account for their actual contributions elsewhere in a score. Require, in every unit real direction of each retained middle evaluation, centered second and fourth moments at most v and f, and centered radius R. Let K bound the sum of squared donor mask evaluations at each odd frequency for each k. The deterministic K=6·31²=5766 suffices.

For arbitrary real Tₖ of the position, use θ=.60, b=.44, and

    Zₖ=E exp((4θ/b)Tₖ),    δₖ²=E(exp((4θ/b)Tₖ)/Zₖ−1)²  under Pₖ.

The grid inequality is

    θ log E exp(H₀/θ + ∑ Tₖ)
      ≤ (b/4)∑ log Zₖ + A₀ + A₁ meanₖ δₖ + A₂ meanₖ δₖ².

Means have denominator 1024, with any omitted δ zero. The same result holds at θ=.55, b=.39 using the last three entries below, allowing .05 weight for a separate energy estimate. All displayed coefficients round upward.

    K      v          f       R      θ=.60                         θ=.55
    1000   2890    57750000  886    5.146  23.865   102.742       5.219  32.656   267.079
    5766   2890    57750000  886    6.913  27.173   143.164       7.004  38.544   390.321
    1000   4000   100000000  935    6.194  45.051   383.512       6.426  73.468  1146.219
    5766   4000   100000000  935    8.142  54.215   569.975       8.460  95.424  1795.932
    1000   5500   200000000 1000    8.253 138.885  2377.841       9.877 340.127  8548.211
    5766   5500   200000000 1000   10.717 191.948  3841.983      13.365 531.411 14677.001

As in terminal/localtilt.md, one may take θTₖ=2√C∑d Re(conj(u_{3k+d})Yₖd)+sWₖ for the two lower energies Wₖ. This adds ∑|u|² to price the translated square. All u must be fixed on this grid. An opening using the same grid requires a further estimate. The δ and normalizer costs are at the higher multiplier shown, so this does not prove the original localtilt table for these inputs.

## Incidence and low vector

At X₂ physical index 15808+128t+l with t in 66..108 and l in 0..127 the independent letter vector is indexed by (t mod 11,l). Each is 128 uniform digits before packing. For fixed l the contributing k are the eight residues of this index modulo 1024 as t mod 8 varies. Within one k there are five or six donors. The pair k,k+512 has distinct phases across both sides since t is fixed mod 4, and 43 consecutive indices in one such class have at most 11 representatives. Each such family of eight k is independent of the 127 other families.

On the eight k indexed by t mod 8 form the 8 by 11 matrix of negacyclic mask actions, summing all occurrences for each row and phase. At X=1 modulo two each nonzero entry is one by odd mask weight. The only nonempty dependent subsets summing to zero are unions of two distinct pairs among {0,4}, {2,6}, {3,7}. Choose {1,5}, a uniformly chosen whole one of the three other pairs, then one uniformly chosen element of each remaining pair. The six chosen rows have an invertible minor modulo (2,X+1), hence over (ℤ/16)[X]/(X¹²⁸+1). Indeed modulo two the ring is local with nilpotent X+1, and lifting an inverse through powers of two is valid.

Consequently the six low outputs together are uniform on a translated subgroup containing every even vector. For this step each packing P has image containing all even vectors, before applying the invertible minor. Conditional on all parities in those six rows the centered within-parity letters are independent sign sums with proxy 21. Within each aligned 32-coefficient interval the parities in all six rows together are independent fair bits. Indeed a dual supported on the interval in those rows would have to map under the transposed masks into the binary kernel of Pᵀ at every phase. Such a kernel element is constant on each pair, zero on singletons and thus divisible by 1+X³², as in terminal/column4.md. Reducing the transposed invertible minor modulo 1+X³² forces all six initial vectors to vanish in this quotient. Interval support then forces zero. Hölder on the four intervals gives parity proxy 1, hence total proxy 22.

A directional linear combination of all eight centered low vectors is the average over these six-row choices of the restricted combination with each coefficient divided by its inclusion probability. To retain the factor 1.5 rather than 2.25, apply Hölder to the exponentials with weights the choice probabilities. Each resulting log moment costs half the squared norm times 22 on its rescaled coefficients. Averaging the squared norms inflates by at most 1.5 since every inclusion probability is at least 2/3. By the squared directional norm 112 of the complex packed evaluation, the joint eight evaluations thus have proxy 3696 times the identity on real coordinates. Summing the four disjoint pairs gives proxy 2·3696. These bounds persist with omitted summands.

## High vector

For a centered real middle projection M obtain a subgaussian proxy g R², with (g,a*)=(.057,10),(.062,9),(.064,9) in order of increasing v. Put V=v/R², U=f/R⁴, A=√(VU). For x≥0 the exponential moment at ±x/R is at most

    1+Vx²/2+Ax³/6+U(exp(x)−1−x−x²/2−x³/6).

For x≤a* bound the quotient after subtracting one and dividing by x² at a* by positivity of coefficients. It is at most g/2. For x≥a* the expression divided by exp(x) is at most

    exp(−a*)(1+V(a*)²/2+A(a*)³/6)+U ≤ exp(−1/(2g)).

Complete the square. The script checks both comparisons.

A centered high is the centered raw projection divided by 256 minus the middle divided by 16 and low divided by 256. At one position its proxy by Hölder is at most

    H=(√(42.5·112 K/65536)+R√g/16+√2464/256)².

Here 2464 is the one-position low proxy, and the raw proxy uses the independent digit signs, packing norm squared two and joint frequency bound K. Within each pair the positions are independent. Hölder between the four pairs therefore gives proxy 2·4H for the joint four complex sums.

## Three-role mixed norm

Group actual columns j by their residue modulo 128. Each group has four columns. Its low terms all use one family l, its middle terms use a second, and its high terms use a third, since 3 is invertible modulo 128. Conversely a family touches three groups, one in each role. Assign its eight T terms wholly to the group where it serves as middle.

Use unnormalized weights a=.08, b as above, c=.08 on low, middle, high. Their sum is θ. Integrate families successively using Hölder at powers θ/a, θ/b, θ/c for their three incident factors. This gives a product of mixed norms per group. By Minkowski each group's bound can be increased by ordering the largest powers innermost. Indeed for p≥q, the Lᵖ norm in x of an Lᑫ norm in y is at most the Lᑫ norm in y of the Lᵖ norm in x. Thus the two roles of weight .08 can always be taken inside, followed by the middle of weight b. No assumption of independent roles within one family and no cyclic cut is required.

For a fixed four-component complex vector z and the low or high pair vector Y with proxy 2s, Gaussian linearization in eight real coordinates gives

    w log E exp(‖z+√C Y‖²/(x w)) ≤ 4w log(x/y)+‖z‖²/y,   y=x−4Cs/w>0.

Start at x=1, use (w,s)=(a,3696),(c,4H) successively and set x=y after each. The total additive price is bounded by 512 times the sum of w(x−y)/y over the two steps, using their current x. The remaining expectation in each group has weight b and exponent ∑ⱼ C|M₁ⱼ+M₂ⱼ|²/(b x)+(θ/b)∑ Tₖ. Hölder across the four columns gives four terms of weight b/4, with square parameter q=4/(b x) and the stated tilt. Only here do the shared middle phases cost four. Inside each column the two tilted positions are independent.

## Pair series

Extract both Z factors. In every directional projection a tilted middle has signed moments bounded in absolute value by mᵢ+δ hᵢ, with

    m₀=1, m₁=0, m₂=v, m₃=√(vf), mᵢ=fR^(i−4) thereafter,
    h₀=0, hᵢ=√m₂ᵢ for i>0.

This follows by Cauchy after subtracting the untilted density. Convolve the two lists with binomial coefficients. For resulting entries zᵢ the column log after normalization is at most the expectation minus one, hence at most

    ∑_{i=1}^112 (4qC)ⁱ i! z₂ᵢ/(2i)! + 10⁻¹²(1+δ₁)(1+δ₂).

Use the angular moment identity of terminal/tiltsquare.md. The omitted Taylor tail is bounded by exp(2qC(2R)²)/2¹¹³ directly even under the new densities. Set δ₁δ₂≤(δ₁²+δ₂²)/2, multiply by b/4 and sum. The checker rounds individual moments upwards, checks every denominator and tail, and uses rational exponential upper sums through 179 with another copy of the last term, valid at arguments at most 75.

## Application and scope

The joint law in universal/missing.md supplies exactly the required periodic grid for identical packets with E₀ zero and the specified parity unit, with the comparison costs and omissions there. Outside an omitted cell use the preceding price directly. With omissions set the affected k to zero throughout the centered estimate, retaining their entire true contribution for a separate price. An adaptive omission cannot simply be inserted into a deterministic translation. Without these input conditions a sufficient finite projection check is to fix the root readings, earlier masks and points, T₁[0:66], T₁[109], all relevant A₁,D₁ and first two B₁ readings and the prefix for compression as in missing.md, verify the eleven-phase projection is onto, then verify the two remaining formal B₁ products are onto through its kernel on the actual digit multipliers. In the affine check retain the quotient before the known linear correction or impose the corrected reading directly as appropriate. Once those indicators have served their purpose they can be discarded in the uniform comparisons. Their cost has not been bounded for arbitrary repeated blocks.

A genuine obstruction to this precise exposure is already present at the root opening. For arbitrary repeated blocks the repeated fixed E₀ digit list on X₁[60:65] is cyclic with period eleven big slots. Its T₁ products are therefore fixed linear combinations of the same V as the eleven interior phases in universal/repeated.md. If even one such combination is nonzero, retaining it is incompatible with full freedom of the eleven phases on any nonsingular circulant fiber. This obstructs this conditioning, not the honest proof. The marginal comparisons of phase10.md or sixlate.md do not jointly fix the other response inputs.
