# Several response witnesses on a subset of raw rows

Use the original experiment in [resample](resample.md) on a response row r∈{0,…,5,10,11}, with C,F and the raw row layout of [sevenbands](sevenbands.md). Fix a band step, using the input alone to choose the ordered bands. Write 2ᴷ for a bound on the number of candidate bad packed response arrays at that step. In the numerical tests we use [rich](rich.md) with the step's enlarged dimension drop a. No independence of native readings outside the chosen raw rows is required.

The following sufficient counts of raw rows work for **five simultaneous bands**, irrespective of D. Require all native field words used on F in the chosen raw rows to be jointly independent uniform, counting a repeated use of a physical word by different planes only once.

| Rows | Complete columns | Sufficient raw rows |
|---|---:|---:|
| 1,4,10 | 20 | 38 |
| 0,2,3,5,11 | 21 | 31 |

The comparisons across different response rows are separate. This is useful for a proper subset of fresh rows. Use the seven-band result instead at full rank. A general test below permits missing words, active subsets and scalar rank deficiency. The common charge for applying any one passing criterion at each of at most ten steps on each of eight rows is below 2⁻¹⁶¹. The comparison of nonnegative tests on each list has factor 1.000000002 as in resample, without retention of the other setup readings. Run [regroup.py](regroup.py) for the table and additional thresholds.

## The simultaneous selection

Choose J of j raw mask rows, a set F₀⊆F and an integer 1≤s≤j−1. Fix the setup and all masks outside J. Let p be the probability over the prospective J masks of hitting the bad list together with passage at L1. At p≥2⁻¹⁷⁰, take s+1 witnesses independently on this same setup. With probability at least 2^(−171(s+1)) they all hit and the following selection holds. Subtract witness zero from the rest. On one chosen big sign, for **every** 1≤i≤s the first i difference rows have rank i on every set of i+1 columns of J.

Indeed at step i each such set already has affine dimension i−1 on the earlier witnesses, by induction using i of those columns when i>1. Hitting their affine span in the i+1 coordinates costs at most 2⁻²⁵⁸, by fixing all but two pivot masks and using injectivity of short masks on the chosen sign as in resample. The union over all sets costs at most 2⁴⁴·2⁻²⁵⁸, so the allowed probability is at least 2⁻¹⁷¹ at each step. This holds even if a single mask is fixed on the bad event.

Reverse the sampling and fix successful mask **rank choices** first. Each of the s+1 candidate arrays determines the integer responses in F₀ on passage. Subtract the first. All terms outside J cancel irrespective of their dependence on the other readings. The resulting equations have integer mask differences as convolution coefficients. A square matrix of these coefficients nonsingular over a big sign is nonsingular on full slots over the rationals. Indeed a determinant polynomial vanishing modulo X²⁰⁴⁸+1 over the rationals would vanish on that sign by monic division over the integers. The polynomial X²⁰⁴⁸+1 is irreducible over the rationals by Eisenstein after translation.

It suffices to bound a fixed target for these differences by 2⁻ᴴ with

    H ≥ (s+1)(K+171)+170.

The list union costs at most 2^((s+1)K). Dividing by the witness probability bounds the prior mass of p≥2⁻¹⁷⁰ by 2⁻¹⁷⁰. The other branch costs 2⁻¹⁷⁰ directly. As in resample, the conditional rank test on the actual passing proposal only needs T and masks. Integration on the full-rank fibers and the prospective factor are unchanged.

## Fractional grouping

For even l≥2 write w_b(l) for minus the binary logarithm of the largest coefficient of (1+x+⋯+x^(b−1))ˡ divided by bˡ, with the division taken before the logarithm. Use linear interpolation between consecutive even integers to define w_b(m) for real m≥2. Denote w₈(m),w₄(m) by u,t respectively. The script rounds the even values down to thousandths before interpolation.

Suppose first that every raw digit in J on F₀ is used and all its underlying field words are jointly uniform. Set n=2048|F₀| and m=(j−1)/s≥2. Use the s difference equations in every column. The following is sufficient:

    H = sn [u−(u−t) min(1/8,4/(j−1))] − 1.

For the s-by-j difference matrix on the chosen sign, delete a zero column if present and otherwise any one column. There is at most one zero column by the simultaneous rank selection. The remaining columns admit a distribution of bases giving each of them marginal probability 1/m. Indeed every set of size h has rank at least min(s,h−1), by applying the corresponding prefix of difference rows, and singletons have rank one. Thus h/m is at most the rank, and total mass is s. For completeness, sort any proposed linear objective on the columns in decreasing order. The greedy basis attains the rank on every prefix, so dominates the proposed fractional vector by summation by parts. Separation gives the distribution.

Enlarge the words to the independent centered grid at density below two. Fourier inversion for the integer equations bounds the target by the integral of a product of absolute raw-row characteristics φᵢ, on the torus of dimension sn. Drop the deleted factor using modulus at most one. The remaining integrand is the weighted geometric mean over bases I of

    (∏_{i∈I} |φᵢ|)ᵐ.

Apply Hölder with those weights. For each basis its convolution map onto the equations has full rank. Thus the integral for an even power l equals the probability that the two independent l/2-copy sums agree in each selected raw digit. This is either by the uniform torus change of variables or by orthogonality and injectivity. For power m interpolate the integrals by Hölder. Each lower digit occurrence contributes u bits and each top contributes t, by the conditional top argument of sevenbands. At most one eighth of the 2048 positions in each slot are tops. Across all 44 raw rows in a given column exactly 32 slots contain a top, so by the basis marginals the mean top fraction is also at most 4/(j−1). This proves the displayed H, with the final bit for grid density.

In the table, use F₀=F. At 20 full columns choose j=38,s=5, yielding K≤132202 and a≤32624. At 21 choose j=31,s=5, yielding K≤133232 and a≤32881. The greedy drop for five steps never exceeds (190464+72·64)/6=32512. All choices are from the input, prior to the proposal.

## Nonuniform support and dependent readings

More generally choose 0≤s_c≤s for each c∈F₀ and use the first s_c differences there. Set n₀=2048 Σ_c s_c. In the map from raw letters to these equations one may first delete structurally zero letters. Require a distribution of sets I of raw rows such that the columns of the map supplied by I span the entire n₀-dimensional rational target, and each row is used with probability at most 1/m, for some m≥2. This requirement can be checked separately on each successful witness tuple, using a uniform numerical bound in the following test.

One simple sufficient rule is a fixed coloring into m disjoint classes, each containing at least s_c+1 rows with a full active slot at c whenever s_c>0. Use each class with probability 1/m. The simultaneous selection guarantees rank s_c on these active rows. One may use different pivot rows within a class at different columns. No disjointness between word groups in adjacent columns of a single raw row is required. One can alternatively keep absent letters formally and remove them by the projection below.

Choose a set of retained field words. Let δ be its scalar rank deficiency, the number of retained words minus the dimension of their joint field image. Project the equations over the rationals modulo the span of all scalar columns corresponding to omitted letters, including any formal absent letters. Write R for the residual rank, which is at least n₀ minus the number of such letter occurrences. This projection may also discard selected occurrences of retained words. It preserves spanning by every I. Clear denominators before Fourier inversion. Now only retained field words enter and their law is dominated by the independent field law at cost q^δ. This charge is **once** for the common setup, independently of s+1. The independent centered-grid extension still costs less than two.

For each I choose a maximal independent set of its remaining **top** columns first, and then complete a basis of the projected equations with its lower columns. Let h be the mean number of chosen top columns over I, or an upper bound on it. Then use

    H = uR − (u−t)h − 32δ − 1.

For the proof the same weighted product now majorizes the full integrand, because its exponent on each absolute characteristic is at most one. For each I and even power l the integral is the chance of zero in the projected equations on the l/2-versus-l/2 differences. Modulo the span of the top columns, fixing the nonpivot lower differences forces every pivot lower difference. These independent digit differences cost the corresponding w₈(l) each. Then hold all original lower letters of all copies. The independent translated top differences cost w₄(l) per top pivot, by fixing all other top differences first. Interpolate to m and take the weighted mean to obtain the formula. There is no conditioning of a lower letter on a previously observed top. In the fractional grouping with all slots used, one can retain its previous top bound h≤sn min(1/8,4/(j−1)), even after projection, by counting all occurrences of tops in I.

This variant can trade rank deficiency for omission of occasional digits and can treat inactive or repeated packets without postulating unconditional independence. It is a sufficient test only, and need not pass on every pattern.
