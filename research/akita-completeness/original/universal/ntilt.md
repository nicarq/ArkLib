# Joint costs of a prospective mask grade, a translated norm and the global tilt

Use the unnormalized measure of nweighted.md, on either assignment, with the same profiles Z. Work before L2 selection. The comparisons of this note use no extra condition on the early F. In addition to the nweighted exclusions one may discard less than 2⁻¹⁵⁰ on bounded events, once per profile and assignment, covering all the tests here. Use the same restriction throughout the calculation. In particular it does not change with the thresholds or slopes.

Run ntilt.py and ngrade.py. For n>0 the scripts upper bound in bits

    log₂ E 1_retained 1_γ 2^(sZ) 1_{Nⱼ>n}

at fixed j<80, with the usual high-digit address k=171(j−2) mod 512. The second result uses the event max_{j<80} Nⱼ>n. At n=0 omit the norm restriction. The global tilt uses all 512 pairs. For any further indicator one may use these upper bounds unchanged, and a separately conditioned L2 point penalty works as in nweighted.md. For a first passing L2 path add the stopping factor separately.

The default of ntilt.py has no grade restriction. In ngrade.py use the mixed assignment. The event γ is a union of three events on the L2 masks. Each depends on the five common donor masks 24 through 28, and respectively no additional mask, mask 23 or mask 29. Each has mass at most min(1,4·2⁻ᵇ), with b the previous cutoff as in mixedpair.md. If a common overlap exception is needed, charge it on bounded events as there. For the five-row assignment only use row=0 in graded. The mask events can be selected at each pre-mask history provided the same dependence and mass bounds hold at every such history. There is no claim about the law conditional on the first passing mask.

For the mixed assignment at profile (4,1.5,.75), s=100, entries in each pair are the worst individual value and the maximum-event value in bits.

    previous b     no N      10000                12000
    no grade                 −11.75, −6.37       −19.65,−14.46
    15             −8.12     −17.26,−12.94       −24.93,−20.49
    30            −22.43     −27.77,−24.64       −34.02,−31.21
    50            −41.66     −44.30,−41.53       −48.92,−46.49
    100           −89.67     −90.81,−87.72       −92.42,−90.05

## Tilted even moments

Fix the earlier observations and consider the prospective masks ξ. Write 10¹² Z=‖Aξ‖² and Nⱼ=‖Bξ‖, and set V=21/80. For an event γ of mass ≤p inspecting only mask rows J, let D be diagonal with κ≥1 on J and one elsewhere. Hölder solely on J and the directional estimate of ../l3/shape.md give

    E 1_γ exp⟨u,ξ⟩ ≤ p^(1−1/κ) exp(V‖D^(1/2)u‖²/2).

Set G=D^(1/2)AᵀAD^(1/2), H=BDBᵀ. Take z≥2Vs·10⁻¹² log 2 with z‖G‖<1. For any complex τ and real vector u,

    |E 1_γ 2^(sZ) exp(τ⟨u,Bξ⟩)|
    ≤ p^(1−1/κ) det(I−zG)^(−1/2) exp(V (Re τ)² uᵀH' u/2),
    H'=B D^(1/2)(I−zG)⁻¹ D^(1/2) Bᵀ.

Indeed take the real part of the exponent inside a positive majorant, enlarge z, and represent the quadratic exponential by the expectation of exp(√(z/V)⟨g,Aξ⟩) over a standard normal g. Apply the preceding directional comparison at √(z/V)Aᵀg+(Re τ)Bᵀu and complete the Gaussian square, using I+zPᵀ(I−zPPᵀ)⁻¹P=(I−zPᵀP)⁻¹ with P=A D^(1/2).

Suppose we have ceilings

    tr G ≤ T,    ‖G‖ ≤ o,    tr (G−aI)₊ ≤ W ≤ T,     0<a<o,
    H=H₁+H₂,    tr H₁ ≤ t,    tr H₂ ≤ v,    ‖H₁‖ ≤ l,   ‖H‖ ≤ x,

with H₁,H₂ positive semidefinite. Put h=1/(1−za), r=1/(1−zo). The two chords of −log(1−zy) give

    det(I−zG)^(−1/2) ≤ exp(((T−W)log(h)/a + W log(r/h)/(o−a))/2).

The chord of 1/(1−zy) above a gives

    (I−zG)⁻¹ ≤ hI+Δ,
    Δ≥0,   ‖Δ‖≤r−h,   tr Δ≤(r−h)W/(o−a),

taking the positive part of the excess over h. Thus H' has the eigenvalue and trace-excess bounds of nquant.md with new ceilings

    t'=h t,    v'=h v + (r−h) min(t+v, x W/(o−a)),
    l'=h l,    x'=r x.

Indeed the extra positive term from conjugating Δ by BD^(1/2) has trace bounded by both ‖Δ‖ tr H and ‖H‖ tr Δ. Round each ceiling upwards, taking x' at least the rounded l' plus one. Apply the circle and Gaussian radial moment proof of nquant.md to the entire tilted expectation. Its prefactor occurs only once. Thus multiply the determinant price by min(1,num(t',v',l',x',n)) for n>0. Charge p^(1−1/κ) at the end.

## Mask row ceilings

Use the global prior and endpoint tests of nweighted.md. For outputs (a,b,t₀,v₀) and (c,u) of those tests put δ=κ−1. If y,w bound ‖A_J A_Jᵀ‖ and tr(A_J A_Jᵀ), use

    o=a+b+c+δy,    T=t₀+u+δw,    W=8(v₀+u)/7+δw.

Indeed the nonzero eigenvalues are those of AAᵀ+δ A_J A_Jᵀ. Use the positive spectral projection for the excess of this sum above a.

The function changes sums the costs of nweighted.md on J alone. The five common mean rows contribute ten copies of the full 512-weight profile. On the mixed assignment row 23 has means on [24256,24576), with the rest partitioned into one 64-cell segment and five complete 128-cell products according to the raw T₁ alignment starting at 15808. Row 29 has means on [29696,29888), the A₁ and late B₁ upper grids of nweighted.md, and the same exceptional, binary and padding ranges as there. Screen each listed grid segment by its own marginal with the trace and spectral tests of nweighted.md. These at most eight segments have total failure below 2⁻¹⁵⁹ by exponent 170, the union over 64 frequencies, density 1.10 and individual extension below 1.001.

Locally start from nquant.md. Add δ B_J B_Jᵀ to the first matrix H₁. Each of ten mean cells adds trace ≤12544 and operator ≤7168 before multiplying by δ. For row 23 one side is a mean for k≥192 and the other cells are raw T₁. In the two classes entirely above this cutoff take m=1 grid and one additional mean. Else take m=2 grids including class 3 in zero-based order, which straddles the cutoff. A mean is covered by the grid costs. At row 29 on k<192 there is one mean and at most one binary cell. At k=192…196 allow one arbitrary cell and one binary cell. At k=341…351 the first cell is A₁ upper, and at k=352…367 it is first-slice upper B₁ of nedge.md. In both cases the second is padding. In the straddling class allow one grid plus the mean and binary operator allowances. For trace there use one grid and one binary allowance since the grid covers the mean.

Each extra grid has trace ≤tcap(i) except on mass ≤2^(−i/4−5) by the logd test at exponent (i/4+6)log 2 including individual extension. This uses only a marginal, including the first-slice upper test of nedge.md. There are at most two. The nquant trace test stays unchanged on the unscaled terms.

For the spectral test incorporate each extra grid with δ additional copies in the exterior Jensen estimate on early F from nshift.md. Thus grid(c,m₀,17) in both becomes grid(c,m₀+1,17+count), with count=δ times the number of extra grid cells, and m₀=57 or 17 as usual. The added one covers a possible forced zero. This applies to both ordinary and endpoint-weighted tests. Add the non-grid operator costs deterministically. If an extra grid was originally treated inside the clean price, move its **original** contribution to the exterior Jensen list too. At k<26 both row-23 cells are early, and row 29 has no extra grid. At all other k of the first eighty, there are only 16 early F cells, at offsets k+512i for i=31,…,46. This leaves room in the original 17 for the one moved entry, either the late T₁ cell on row 23 or the A₁ or first-slice B₁ cell on row 29. These alternatives are used separately. The late grid and A₁ may be left until exterior Jensen by independent substitution. For B₁ the preceding clean and affected estimates are uniform in the fixed prefix, then use nedge.md. No row must remain independent of the other summands of Jensen. Keep the old upper costs on the shortened clean list. The directed subtraction of the old grid term in broaden cancels its identical addend in both with 10⁻²¹ extra slack.

## Synchronized quantiles

Use one common positive comparison as in nweighted.md and nfixed.md, extended by nedge.md and nshift.md. Impose every good exposure indicator before using moments, dropping unrelated restrictions separately for each test. For likelihood truncation use the minimum with the common good weights, or their product, so the losses are subadditive. In particular the comparison of nedge for the consistency component is a submeasure on the original variables. No substitutions in that marginal must preserve the global tests. The additional omitted mass for all local tests is at most 80·2⁻¹⁶⁸ by those notes, in addition to the eight segments above. Normalize by the common 1.10 as in nfixed before comparing quantiles, leaving the unrestricted L1 point as the reference measure. All local failure estimates below are on this submeasure at each fixed L1 point. The prior tests of nweighted can drop the additional indicators and have their unconditional estimates there since their unreduced experiment is independent of the L1 point.

At level q=1,…,160 set i=4(q+1) in nquant and use the extra trace screens above. Take prior level I(q) rounding q+2 up to even and endpoint level J(q) rounding q+7 up to even, capped at 110. Stop at any desired Q≤160, before the determinant diverges. For a fixed endpoint the mass failing to have all three tests at one level through q is at most

    p_q + 1_{endpoint fails at J(q)},    p_q=2^(−q−1)+2^(−I(q))+2^(−q−4).

This follows by testing just level q and the union bound. The endpoint indicator has mean ≤2^(−J(q)) and vanishes at level 110. Let F_q(b) be the running maximum of the determinant times local even-moment price for knot b at these levels. Sum by parts on the first passing index, using Q for failures and p₀=1. The bound before the mask prefactor is the expectation over endpoint knots of

    m(b)= Σ_{q=1}^Q (p_{q−1}−p_q) F_q(b) + p_Q F_Q(b),

plus the surcharge Σ_{q=2}^Q 2^(−J(q−1)) max_b F_q(b) omitting terms at J=110. Indeed the endpoint-indicator cost multiplies F_q−F_{q−1} which is bounded by F_q. Bound the expectation of m by the convex envelope of nquant.md. Multiply by 1.10 and the mask prefactor. This part covers all successful indices without conditioning a test on previous failures.

The overflow has mass ≤1.10(p_Q+2^(−J(Q))) before mask sampling, dropping the second term at 110 if desired. It therefore has mass at most p times that bound including γ. If Q=0 take 1.10p. Use the retained nweighted.md moment at each larger listed slope t with Hölder, then take the smallest result. This uses the same global truncation across all estimates. Add this overflow to the previous bound and minimize over κ separately for each grade summand. The arithmetic uses the upward Decimal convention of nweighted, integer dyadic numerators at denominator 2¹⁶⁸ for p_q and upward log prices. The upper z has denominator 10²⁴, hence za, zo and their subtractions from one are exact in the used range. The difference r−h is computed as z(o−a)rh. The upper rounded W is used consistently in both chord terms, with T≥W checked. All exponent choices can be changed before observing the masks and endpoint. The calculation proves no bound on discarded histories after inserting the unbounded tilt.
