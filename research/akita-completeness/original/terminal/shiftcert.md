# Fewer matrix conditions in the clipped L4 estimate

This refinement uses dualcert.md, incidence4.md, heat.md and envelope4.md. The preceding comparison and selection requirements are unchanged. Run python3 -B shiftcert.py after dualcert.py. This supplementary check does not require archived traces.

Write G=AᵀA/10⁶ as in dualcert.md. Let Δ be block diagonal with blocks δᵢ I₁₂₈, chosen on the frozen exterior. In Four take any nonnegative δᵢ of sum at most 9. In Full use 0≤δᵢ≤1.5 on rows 0 through 5 and zero elsewhere. In particular the constant 1.5 on the first six rows is allowed. Write B=G−Δ and G′=B₊, the positive part obtained by replacing negative eigenvalues by zero. Each prospective mask has squared length exactly 31. Thus xᵀGx≤279+xᵀG′x with no positivity hypothesis on B. Apply the original calculation with G′ and center 324 in place of 603. The constants supplied by rate() do not change, since this is an upper bound on the centered random variable after all the grid estimates.

The output weights have period four and the subtraction is constant on each row. Thus B and its positive part still commute with the simultaneous signed shifts by four. Choose a leading conjugate plane, writing G′=LLᵀ+H and HL=0 as in dualcert.md. Its eigenvalue is μ. Write Pᵢ for the diagonal of the orthogonal projector onto this plane. Use five tests in Four and four in either Full version.

    quantity                        Four         Full
    μ ≤ λ                           24.3          24
    ‖H‖ ≤ f                          5.1           4.5
    ‖H‖_F ≤ F                         64            47
    tr H ≤ D                        1715       automatic
    (3/8) Σ Pᵢ² μ² ≤ k λ²         .00130        .00123

## Full trace

The argument works also with H taken from G′/η for any η≥1. Rows 7 through 10 are identical. Their contrasts are in the kernel of B and G′, hence also of H. Let P project onto the common row combination and row 11, dimension 256. The trace of G on a row is 224 times its physical energy in millions, by summing shifted output weights. There are 2128 packed mean cells of energy 56 and 192 binary comparison cells of energy at most 224 in these five rows, even when a comparison word has all 32 bits set. Hence tr PG≤224(2128·56+192·224)/10⁶<37.

Let S=sign B, with sign(0)=1. For any orthogonal projection R≤P of rank n put g=tr RG. Since ΔR=0 and SGS=B+SΔS,

    tr R|B| = tr RGS ≤ √(tr RG · tr RSGS) ≤ √(g(g+1.5n)).

This is Frobenius Cauchy applied to G^(1/2)R and G^(1/2)SR. Thus tr RH≤tr RG′≤(g+√(g(g+1.5n)))/2. Taking R=P gives tr PH<81. The first seven rows contribute at most 47√896 by Cauchy on the diagonal, so already tr H<1488.

For the original allowances improve this by singling out the two-dimensional real plane J of the first conjugate pair in the common row combination. Its complex unit vector uses exp(πik/128)/√128 times 1/2 on each of the four rows. At each column the four equal mean responses add coherently, with average squared output weight 7/4. Write m for the physical packed mean, −1/2 times sixteen ones, forty-eight twos, sixteen ones and forty-eight zeros. By negacyclic convolution,

    tr JG = 2·4·512·(7/4) |m(exp(πi/128))|²/10⁶ > 22.

Here J denotes the plane projector. For a lower bound resolve the sum along the angle 39.5π/128 up to overall sign. Use cos x≥1−x²/2 and π<22/7. Consequently R=P−J has g<15 and n=254, giving tr RH<47. Also tr JH≤2f=9. Thus tr H<47√896+47+9<1463. This proof does not use an earlier energy, spectrum or occupancy test.

## Other estimates

A zero eigenvalue can use an arbitrary invariant plane in the kernel. For both tables the last condition implies the fourth-power condition of dualcert.md. The other conditions there follow from this table, with the following adjusted constants. For the diagonal square sum use V=F² and for the maximum use l=f. The mixed diagonal sum divided by λ is bounded by (μ/2λ) ΣPᵢHᵢᵢ ≤ √(2k/3) F, which the checker rounds up to 1.89 or 1.35.

For the remaining two estimates take the common value μPᵢ/λ per residue class modulo four per row. There are 48 classes and 32 positions in each. The total over these 48 values is at most 1/16, and their sum of squares is at most k/12. Thus each is at most √(k/12), bounded by c=.0105 or .0102 respectively. Since no class contains more than one position of index 126 or 127 modulo 128, the exceptional-coordinate bound 1/16 follows immediately.

For the original measured opening thresholds the conclusion of dualcert.md follows. More generally use incidence4.md on G′, normalizing by η so that G′/η meets the indicated tests. The logarithmic incidence index may be 130. The available log allowances are 2,6,5 for Four, Full, Full with earlier donor respectively. In the two endpoint versions one may include the indicated exterior-dependent opening excess via the factor exp(.000108δ) from incidence4.md. The main log prices before these allowances are at most −95.53, −98.40 and −98.29. Under the ordinary comparison W=1, the same exp(110) clip applies. There is no unpriced claim that these matrices arise typically on the actual setup.
