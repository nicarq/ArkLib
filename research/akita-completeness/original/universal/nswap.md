# Paired eigenvalues and a separate cost for a mixed opening row

Use ncurve.md and ncurvejoint.md on the same retained actual law, masks, two choices of donor cells and weak lift only. This refines their estimates. Check npairmom.py through nswap.py and nswapjoint.py after the ncurve checks. The columns below have the same meanings as in ncurve.md. Each entry is a lower bound on negative log₂ of the prospective tail mass before L2 selection.

    threshold      fixed    all 512   first 80 j
    10000     20.77     14.59     17.68
    11000     27.72     21.67     24.76
    12000     34.65     28.70     31.76
    13000     41.54     35.66     38.71
    15000     56.93     51.47     54.87
    16000     64.76     59.40     62.94
    20000     96.79     91.70     95.48
    24000    129.30    124.41    128.37

## Splitting the Fourier energy rather than the rows

At fixed earlier data choose one covariance proxy from ncurve.md on the local rows meeting E or H₀. Denote the variance ratio by δ and the mask diagonal by D, with δ on those rows and one elsewhere. Let B be the weighted local response map, A the weighted global response map of nweighted.md. Both transform consecutive real mask indices by negacyclic convolution before the output weights.

In either map first include the scalar weights that are constant within a whole output cell. Transform unitarily into negacyclic frequency coordinates and form the product with its adjoint on the output side. Before the within-cell weights it is block diagonal with positive blocks M_f. The trace of M_f is the sum of the squared ordinary evaluations at f of all the input cells, scaled by the scalar output weights and mask variances. Thus if the latter sum splits as S_f+T_f according to any partition of the cells, the matrix admits a positive splitting **with those two traces**. Take M_f times the two trace fractions, using zero when both vanish. This operation is valid even when the original cells share input or output rows.

Sandwich this splitting by the square root of the within-cell weight matrix, unitarily equivalent to W=2I−11*/4 on each quartet and copied over the outputs. Its diagonal entries are 7/4. Consequently the first summand has operator norm at most 2 max S_f. The second summand contributes exactly (7/4) Σ_f T_f to the trace, which is 224 times its total scaled cell energy by Parseval. These statements also bound the trace above the first operator ceiling by the trace of the second summand. They apply to the input-side operator by equality of nonzero eigenvalues.

Apply this locally to regular cells, including binary, and to E and H₀. In the notation of ncurve.md the first trace and operator ceilings t,l stay unchanged. For the other trace use only

    s = ceil(δ(224² r B₀ + 3211264 h)),

where B₀ denotes the endpoint knot. No trace for the regular mixed partner is included twice. Apply the same argument globally to the ordinary and exceptional cells of nweighted.md. Write a,b,t₀,v₀ for the prior bounds and c,u for the endpoint bounds there. Both global masks 12 and 13 receive the factor δ, so one can take

    o=a+b+ceil(δc),    T=t₀+ceil(δu),    W₀=v₀+ceil(δu).

Indeed the endpoint category consists of exactly those two rows. Decreasing other mask variances can only decrease each of the scalar frequency and energy bounds. The global trace excess above a has bound W₀ by the proportional splitting. The operator ceiling o still uses the quartet argument of suffixcap.md.

## Operator ceiling with one extra cell

Write A₀=1432804 for the individual operator cap and d_i for 7/4 times the quartet energy of cell i at the quartet under consideration. Let D_E be the sum of d_i for E. The four cells of the two full opening rows are always in E. There is at most one further exceptional cell. When it is in E, it is opening 64 at 14336+k for k<32, whose partner is opening 80 at 14848+k. This partner is among the released interior openings. When it is in H₀ we use no special treatment of its partner. Indeed at 416≤k<448, opening 109 is in the first half of X₂ row 15 at 15360+k. Its partner at 15872+k is in T₁[3], one of the earlier products, which may have arbitrary dependence on the rest of F. Count it once in the F list. Both opening 93 and its partner 77 belong to row 14.

When r=4, set P=0. Use the unchanged regular spectral test and the direct exceptional cost δ(D_E+hA₀) at the quartet. This follows by scalar trace splitting even when h=1 and the regular partner shares its mask. Only when r=5, choose a number P equal to 7 or 10 and set z=P/(P−1). Apply the square norm inequality to the mixed row: the exceptional part costs z times its own contribution to the positive output-side matrix, and the regular partner costs P times its own contribution. This follows on each output test vector by applying the scalar inequality to the two images under the adjoints. Split the other rows by whole masks. Thus in the regular spectral test charge the fresh grid partner with multiplicity P. A forced final zero can add at most one to its transformed mean.

Each entry from an exceptional input mask into a single output has operator norm at most √A₀ on the quartet before δ. This is the one-cell calculation of suffixcap.md. Bounding the norms of the two output vectors by the scalar envelope with rows (1,1,√z) and (1,1,0), in some order, gives a squared operator ceiling of

    δ A₀ (4+z+√(16+z²))/2.

Also the original quartet bound with regular multiplicity one gives δ(D_E+hA₀) plus the regular operator cost. The increased regular charge covers its original value too, so use the lesser exceptional cost. In both cases use δ(hA₀+min(D_E,a₀)) where

    a₀ = min(112·224rB₀, rA₀, limit(P)−hA₀).

Here limit(P) rounds up the displayed scalar bound without δ and limit(0)=5A₀. Apply the chord of nprice.md to min(D_E,a₀); its sum over 64 frequency representatives is at most 4·112·224rB₀. This gives the formula lines, rounding the negative exponent towards zero. The unweighted test for l need not charge an increased partner. The whole spectral test for x uses this new mixed cost with the chosen δ and no further interpolation. For P>0 the partner grid is incorporated in the clean branch of ncurve at denominator c−a. Keep all energy and ordinary tests unchanged. The resulting test maximum Y has the same conditional expectation bound. For the unweighted calculation use the best complete integral of a fixed δ at each endpoint knot. This minimization at a fixed knot is legitimate because the entire upper bound including Y is computed there before averaging that knot against the unrestricted endpoint law.

## Paired eigenvalues

All the real operators in the response comparison commute with simultaneous negacyclic translation by four on their input or output sides. Indeed multiplication commutes with translation, and both the diagonal output and input mask weights have period dividing four. This applies also to H' in the tilted comparison because inversion preserves the commutation relation. On each real eigenspace of the positive operator the translation is orthogonal with 32nd power −I, so has no real eigenvalue. Therefore the positive eigenvalues occur in pairs, including multiplicities.

Suppose the trace is at most t+s, the operator norm at most x, and the trace excess above l at most s, where x>l>0. Put

    m=floor(s/(2(x−l))),    y=l+ceil((s−2m(x−l))/2),
    R=t−2(m+1)l.

For every integer p≥1,

    tr H^p ≤ 2m x^p + 2 y^p + R l^(p−1).

Indeed subtract λ l^(p−1) from λ^p in each term and drop nonpositive remainders. Above l the resulting increasing convex function of λ−l vanishes at zero. In the list with one member from each pair, the excess has total ≤s/2 and each entry ≤x−l. Moving mass to the largest unfilled entry gives m full values and one remainder. On rounding the remainder upwards one may drop its additional negative linear term in the bound. This gives the claimed inequality, even when R is negative.

Insert these power ceilings in the nonnegative logarithmic series of nquant.md, so the coefficient majorant of Gaussian radial moments is now

    (1−2xz)^(−m) (1−2yz)^(-1) (1−2lz)^(−R/(2l)).

The coefficients remain nonnegative by construction. Multiplying the derivative by the three linear factors and equating coefficients gives the integer recurrence of npairmom.py for the coefficients times p!. The floating loop only selects a positive moment order. The second loop uses integers and the previous upward circle coefficient. The colex prefactor K^(r−2+h) is used once.

## Tilted application

Use the same retained measure as ncurvejoint.md. Fix the proxy index throughout one full application before minimizing. The calculation sc uses the global ceilings above and the determinant and resolvent chords of ntilt.md. For its h₀,r₀,w with w=W₀/(o−a), use the local ceilings

    t'=h₀t,  s'=h₀s+(r₀−h₀) min(t+s,w x,w l+s),
    l'=h₀l,  x'=r₀x.

The third option for s' follows by splitting the input-side local positive operator at lI. Its part below l has norm ≤l and the upper positive excess has trace ≤s. Against the resolvent excess of trace ≤(r₀−h₀)w and norm ≤r₀−h₀ this gives the indicated bound. The paired calculation applies to the full tilted covariance with these ceilings. Since the global determinant now also exploits the smaller variance, the prefactor must multiply even the bound obtained without the local constraint. Thus use K^(r−2+h) times the determinant times min(1,num).

Partition the endpoint by its first passing level in 6,10,16,24,36,56,82,110 of nweighted.md. For the first level use the local endpoint envelope; for any later level use knot 64 directly and the preceding endpoint failure bound 2^(−last). This partition is a function of the endpoint alone. At every fixed endpoint add to the maximum Y only the prior failure family with multiplier 1.01·2^q at I(q) the even ceiling of q+6, for −4≤q≤156. As in ncurvejoint.md there are at most 81 distinct levels. The resulting conditional mean including 1.10 is at most 1.10(1.04+81·1.01/64)<2.57. The stopping index Q is chosen separately at each endpoint level before observing any of the tests. For Y above 2^Q the joint mass in that endpoint bin is therefore ≤2^(2−Q−last); use the global retained moment at each larger tabulated slope as in ncurvejoint.md. The rest is handled by the same ratio subdivision, with the paired moment price. All costs, including the overflow, are inside the final minimization over the three variance choices.

The following are upper bounds from nswapjoint.py for the same base-two logarithm of the weighted integrals as in ncurvejoint.md.

    profile     s       n       fixed     all 512    first 80 j
        1    100   12000     −22.21     −15.89     −18.77
        1    100   15000     −38.70     −32.91     −36.09
        1    100   16000     −44.48     −38.80     −42.03
        1    100   20000     −67.25     −61.49     −64.57
        0    200   12000     −19.53     −13.16     −16.09
        0    200   15000     −34.78     −28.93     −32.09
        0    200   16000     −40.15     −34.44     −37.62
        0    200   20000     −61.65     −55.72     −58.69
        1    150   12000     −16.42      −9.90     −12.76
        1    150   15000     −29.96     −23.94     −26.97
        1    150   16000     −34.71     −28.81     −31.85
        1    150   20000     −51.86     −44.55     −47.23
