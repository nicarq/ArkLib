# A pre-T₄ energy test for the original L5 exhaustion probability

This is a written bound and an integer certificate in the stock ideal model of original/Challenge.lean, using the existing estimates in original/uniform/uniform.md, original/uniform/range5.md and original/quadratic/positive.md. Paths in this note refer to research/akita-completeness. The bound uses no shape test on Gram blocks and no condition on the realized L5 range statistic Z from the quadratic proof. It replaces those by energy information available **before exposing T₄** and a rank test on the actual earlier observations. The statements concern the original first-passing process. No new test is made by the prover or verifier.

Fix any admitted f and ordinary query r before the shared ideal setup. Call H₅ the event of reaching the L5 search and exhausting its 4,096 trials. For each test below with failure allowance ε,

    Pr[H₅ and the precursor passes] ≤ ε · Pr[reached L5 and the precursor passes].

In particular add the actual reached mass outside the test to ε for an unconditional bound. That remaining mass on worst-case inputs is open. Full rank is a hypothesis and fixing the entire physical state can bias the setup.

## The precursor

The rank test and the terms known earlier are defined under an observation order below. On arrival at L5 take the 560 physical 128-word cells consisting of the first-passing z₄ digits followed by the opening digits. These terms do not require T₄. Let E₀ be their total energy after packing. For j=0,…,127 let e_j be the sum of energies over those of the 560 cells at positions congruent to j modulo 128. Put

    n_j = 4 + 1{j<48},
    t_j = 1{j is (565+6s) mod 128 for some 0≤s<56},
    l_j = 7 − n_j − t_j.

The 56 listed residues are distinct odd positions. The l_j are 1,2 or 3. Define

    A₀ = .0001234,   A₁ = .00011133,
    C₀ = 10^-12 · (102,600,4500),   C₁ = 10^-12 · (86,540,3400),
    b_j = Σ_{g=0,1} C_g[l_j] (1+A_g e_j/(128 n_j))^(31 n_j) (1+7 A_g)^(31 t_j)

with C indexed from one. Everything here uses only squared physical energies. Let d be the scalar rank loss of T₄ on the earlier fiber, out of 7168 possible coordinates. The following are sufficient tests.

| d | E₀ at most | Σ b_j at most | max b_j at most | extra condition | ε | upper probability of L > .0057 |
|---|---:|---:|---:|---|---:|---:|
| 0 | 23,500,000 | .0033 | .000235 | none | 2^-144 | 2^-27 |
| 0 | 24,000,000 | .0038 | .00025 | none | 2^-136 | 2^-17 |
| ≤3 | 23,500,000 | .0033 | .000235 | odd b_j ≤ .00001 | 2^-138 | 2^-19 |
| ≤4 | 23,500,000 | .0033 | .000235 | odd b_j ≤ .00001 | 2^-136 | 2^-16 |
| ≤5 | 23,500,000 | .0033 | .000235 | odd b_j ≤ .00001 | 2^-132 | 2^-12 |

Here L is a sufficient Fourier price on the actual physical source, defined below with a different tilt from the archived test. The last column is a bound over the same precursor fiber. Its exceptions are **already included** in ε by integrating the entire exhaustion curve. Charging them as failures at cost one would lose the exponential conclusion.

Both datasets of 48 recorded physical sources from original/paired passed all the energy-side conditions in the first and last rows. Their maxima, rounding each b_j up separately at 10^-12, were

| Batch | E₀ | Σ b_j | max b_j | max odd b_j |
|---|---:|---:|---:|---:|
| paired | 23,261,717 | .003283202967 | .000234134777 | .000000003800 |
| paired-check | 23,204,027 | .003281516135 | .000179454347 | .000000003348 |

The two inputs of a pair are correlated. The recordings supply a scale check only. No rank conclusion is inferred from those files.

## Earlier observations and shared setup

Condition on all point coordinates and all nonces through L4, which in Stock.Coins are independent of the uniform tape U over F of order Q=2³²−99. Only selected masks are used in the following procedure. Starting at the fixed native input, at each level h=0,…,3 first decide its entire first-passing search at the now known source. On failure stop. On passage observe the images T_h. In addition take the scalar setup readings in the successive calculations of Stock.suffix needed to form the next source. For clarity, at h=0,1 one may take the high setup product in aQuotient and the ordinary outer and opening products. At h=2,3 take the reduced outer and opening products. Take the needed outputs of the first binary compression, including high quotients at h=0,1. Further reads whose outputs are discarded are unnecessary. At each step use the actual coefficients, already fixed by previous answers. Reduce observed words in F. These are affine observations of U because the other product factor is fixed at the time of reading, and subsequent digit and bit functions are applied to known words. The procedure can use fewer readings whenever the current source and all earlier decisions are fixed by them. All coefficients are as in original/StockSource.lean and original/StockFold.lean.

Every fixed nonempty transcript leaves an affine uniform U by induction, since the next linear function is determined by the current transcript. Holding earlier search indices causes no reweighting within such a fiber. In particular, after S₄ is determined the first-passing L4 search uses only S₄ and its independent attempts. The L4 partial opening also uses only S₄ and the fixed point. The L4 suffix is empty. Thus L4 passage and the precursor values are fixed, including the actual 512 response cells and 48 opening cells, before observing the images T₄. No factor 4096 or inverse admission probability is incurred in this argument.

Write V for the kernel of all setup readings so far. Restrict the linear map Stock.images U four S₄ to V and let d=7168−rank. This is the real setup incidence with the same first 7·256 cells of U used by every block, not a fresh setup. At d=0 T₄ is uniform on F^7168 by translation. Otherwise choose 7168−d independent output coordinates using only the observation matrix. The omitted d scalar words are arbitrary functions of the others. The test does not inspect any T₄ values. The remaining proposal arrays at L5 are independent of all these data.

## The Fourier price and the filter

Use the proof in original/uniform/range5.md with R=197/200, M=1024 and α=.7115 from original/uniform/uniform.md. For each frequency ν put

    h_ν(a) = |cosh((−log R+i 2πν/M)a)|,
    w_ν = 128(R^2016+R^2081)/(M α^7 |1−R exp(−i 2πν/M)|).

For a cell of physical magnitudes a_k write F_ν=(Σ_k h_ν(a_k)/128)^31. Define

    L = Σ_j L_j,      L_j = Σ_{ν=0}^{1023} w_ν ∏_{cells in column j} F_ν.

The full-shell support average of a product of h_ν is bounded by F_ν by the elementary symmetric mean inequality on that row. Keeping the product instead of pooling the seven means is valid by independence of full-shell masks. Fourier expansion of the periodic geometric majorant, the two endpoints, and transfer at cost α^-7 give that L bounds the probability of any range failure on the inner product law. This only uses independent signs before filtering. The actual stock rounded filter and full-pool event are still charged through the factor .9927.

At E₅≤47,009,140 we have 31 E₅≤1,457,283,367 as required by Stock.admits. By the uniform theorem the energy test passes with inner probability >p=.02812. Hence the actual stock admission probability is at least .9927(p−L) if positive. In particular at L≤.0057 it exceeds 1/45 and (44/45)^4096<2^-132. No independence of range and energy is needed.

Group ν=1,511,513,1023 into g=1 and the rest into g=0. For 0≤a≤64 the integer checks give h_ν(a)≤1+A_g a². Thus the n_j known cells contribute at most the first power factor in b_j by arithmetic-geometric mean. The field digits at width 128 and radix 64 have five low planes and one top plane with entries of magnitude ≤2 since the representative is centered. After Stock.pack a top cell has energy at most 224·4=896. This gives the other power factor. There are 56 groups of six such T₄ cells starting at position 560. The 280 lower cells are left for averaging.

## Reference law and the cell moment certificate

The exact law on the independent field words of T₄ is dominated by the full centered 32-bit grid with density ≤(2³²/Q)^7168 < 1.001. The five low planes are independent uniform digits in [−32,31] because the grid is consecutive of length divisible by 64^5. Ignore top digits after the deterministic bound. A lower plane has 32 independent single digits and 48 independent pairs yielding the two magnitudes |a+b|, |a−b|. All lower cells use disjoint digit variables. Hence the following column majorants are independent across columns **on the comparison grid**.

For a deficient projection discard any singleton or whole logical pair containing a missing word, charging the upper value 1+1024A_g or 2+4096A_g for the sum of h on that unit. Indeed (a+b)²+(a−b)²=2(a²+b²)≤4096. A missing word affects one logical digit in each of the five lower planes of its image. Replace these units before using the grid comparison. The majorant now depends on the independent words only. Let d_j count the missing words in the l_j images contributing lower planes to column j, counting each affected occurrence. Thus ∑ d_j=5d, of which 3d occur on even columns. This handles arbitrary correlations of the missing data with everything else.

For the moment calculation define Y_g as the weighted sum over ν in g of products of the l=l_j lower-cell F_ν, using the indicated replacements. Let m=d_j≤6. With D=1.1 and β_l equal to 1.10 at l=1 and 1.09 at l=2,3, the certificate proves simultaneously for all integer r=1,…,52

    E_grid Y_g^r ≤ (C_g[l] β_l^m)^r D^binom(r,2).

Here is the calculation. Use upper-rounded magnitudes h throughout, which is allowed by monotonicity. For any positive tangent y and an unmodified cell, the r-th moment is at most

    y^(31r) ( E exp(t(h(a)−y)) )^32
            ( E exp(t(h(a+b)+h(a−b)−2y)) )^48,       t=31r/(128y).

This follows by log x≤x−1 applied to the arithmetic mean divided by y. Each expectation is a finite average on 64 or 4096 possibilities. Let Δ be the maximum of zero and the two differences of the charged missing-unit values from their respective upper-rounded grid means. Jensen in the denominator shows each dropped unit increases this upper estimate by at most exp(tΔ). Thus the L^r norm for l cells and m deletions is at most the unmodified cell root to power l times exp(31mΔ/(128y)). A different tangent can be used at each frequency, moment and multiplicity.

Apply Minkowski over frequencies within g, with their weights w_ν. Cosine symmetry permits using representatives ν=0,…,256 and summing the corresponding kernels. The program column.py computes the norm bounds at orders 1,2,3,4,6,8,12,16,20,24,28,32,36,40,44,48,52. For intermediate orders interpolate raw moments by Hölder between adjacent orders, then compare to the displayed formula by integer powers as in verify.py. The tangents and root guesses can be proposed in floating point since every positive tangent is allowed and the inequalities are verified by integers. Exponential upper bounds use exp(x)≤(1−x/2^24)^(-2^24) for x<2^24 with upward-rounded arithmetic. The inputs h and weights use the half-angle enclosures in original/l3/certificate.py.

Applying Minkowski to the two groups gives grid majorants U_j of L_j with

    E_grid U_j^r ≤ b'_j^r D^binom(r,2),      b'_j=b_j β_{l_j}^{d_j}.

For full rank b'=b. More generally any measured rank pattern with d_j≤6 and the indicated adjusted weights can be used, even when d>6. In that case use E₀+10240d for the known energy bound below.

## Combining columns and integrating exhaustion

Compare to a sum of independent lognormals b'_j Y_j with log Y_j of mean −log(D)/2 and variance log D. Their r-th moments match the upper bounds through 52. This is only a convenient representation of a positive moment sequence. By the multinomial formula, every raw moment through order 52 of the sum of the independent U_j is bounded by the corresponding moment of this auxiliary sum. If ∑b'_j≤a and max b'_j≤b, concentrate the weights into floor(a/b) copies of b and one residual a mod b. For fixed total of two weights the expected r-th power is convex and symmetric in the split by exchangeability, hence is maximized at an endpoint. Iterate, after enlarging weights if necessary. The code uses just binomial convolution of the integer moment bounds.

For d≤5 and the first table bounds on b_j, put

    a=.0033+3·.000235(1.09^d−1)+2·.00001(1.10^d−1),   b=.000235·1.09^d.

The inequalities on b' follow by the secant on [0,d] in the deletion counts, since every even column has l≥2 and the odd counts sum to 2d. For d=0 the same formulas hold directly. Let M_r bound the r-th grid moment of Σ U_j/p by the above convolution. The last column of the theorem uses 1.001 M_52 (p/.0057)^52.

Put B=4096·.9927 p, x=L/p. On a fixed physical source satisfying the energy cap the exhaustion probability is at most min(1,exp(B(x−1))). For all x≥0,

    min(1,exp(B(x−1))) ≤ exp(−B) ∑_{i=0}^{51} (Bx)^i/i! + x^52.

When x≤1 factor out x^52 from the series tail, and otherwise use that last term alone. This positive polynomial is the reason the moment comparison is sufficient. Thus the average contribution at allowed energies is at most

    1.001 [ exp(−B) ∑_{i=0}^{51} B^i M_i/i! + M_52 ].

The code bounds exp(B) from below by its sum through 300. With a=.0033 and b=.000235 the displayed value is below 2^-144. There is no conditioning on the event that L is small.

## Energy and checks

For upper bounds on E₅, include all top cells at 896 each. Each missing scalar can add at most 5·2·32² beyond the energy on an independent completion of the lower digit grid, by the exact packing identity. With u=10001/10000 and uniform digit a in [−32,31], put M=E[u^(a²)]^32 E[u^(2a²)]^96. The remaining probability of exceeding the cap is at most

    1.001 M^280 / u^(47009140−E₀−56·896−10240d).

This is <2^-213 at E₀≤23.5m and d=0, and <2^-141 at E₀+10240d≤24m. The theorem's totals include this term. At smaller effective ranks this term must be recomputed if the latter limit is exceeded.

Run `python3 -B verify.py` from this directory. The program regenerates the norm tables directly, checks the intermediate orders and evaluates both full and deficient rank totals. Optionally pass one or both paths to directories of 48 raw sources as in the [paired experiment](../paired/README.md). The additional checks use only the first 560 cells of each recording for the energy and column conditions. They do not inspect rank.

The main missing step is coverage of the precursor, including rank of the **actual** shared-tape projection. This proof neither replaces the original filters nor gives a pointwise estimate after fixing the entire tape. It estimates the joint L5 contribution for a measurable family of prior fibers.
