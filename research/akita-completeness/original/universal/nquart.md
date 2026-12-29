# Quartet correction for the pair and global tilt

Keep nswap.md with the earlier proofs and checks cited there. Use the weak lift, either donor assignment and the entire prospective L2 tuple before stopping. For the unweighted comparison only use the further local choices and boundary charge of ntiny.md. For the weighted comparison keep nswap's original pair classes and nprior.md's common global restriction, intersected with the earlier good weights of ncurvejoint.md. Run nquart.py and nquartjoint.py after nprior, nswap and ntiny. Include the stopped comparison separately.

The unweighted table lower bounds −log₂ of the reached tail mass at one pair or the indicated maximum. The fixed column takes the worst over all k.

    threshold     fixed    all 512    first 80 j
     8000      8.97      2.02      4.27
     9000     14.94      8.54     10.67
    10000     21.61     15.61     17.72
    11000     28.93     23.07     25.21
    12000     36.43     30.58     32.65
    13000     43.91     38.05     40.03
    14000     51.94     46.45     48.50
    15000     60.15     54.79     56.79
    16000     68.61     63.22     65.08
    18000     85.60     80.38     82.29
    20000    102.58     97.43     99.33
    22000    120.42    114.97    117.02
    24000    137.99    132.15    134.44

These are upper bounds on log₂ of the retained integral of 2^(sZ) times the given tail indicator. Use the same profiles as nprior. The joint discarded mass on bounded events is the nprior allowance plus 2⁻¹⁵⁸, as in ncurvejoint.

    profile    s      n      fixed    all 512    first 80 j
        1    100   12000     −24.14     −18.02     −21.06
        1    100   15000     −42.38     −36.72     −39.97
        1    100   16000     −48.74     −43.15     −46.39
        1    100   20000     −74.15     −68.76     −72.08
        0    200   12000     −21.87     −15.70     −18.74
        0    200   15000     −39.19     −33.50     −36.69
        0    200   16000     −45.29     −39.64     −42.82
        0    200   20000     −69.25     −63.69     −66.82
        1    150   12000     −19.08     −12.79     −15.75
        1    150   15000     −34.81     −28.94     −32.03
        1    150   16000     −40.22     −34.37     −37.45
        1    150   20000     −61.07     −55.42     −58.51

## The two alternatives

On one quartet let M be the maximum of the four pre-weight frequency block operator ceilings and Q their sum. By suffixcap.md we may bound the squared operator by compressing the four scalar ceilings with W=2I−11*/4. This gives at most

    max{(7/4)(M+(Q−M)/25), (6/5)Q}.

Indeed with Q≤1.5M the largest eigenvalue, being convex in the four entries, is at most that of (M,Q−M,0,0) by permutation symmetry. The chord through the endpoints Q=M and Q=1.5M is bounded by the first line. At the second endpoint use the positive matrix with diagonal 1.75 and .875, off-diagonal squared .5/16 in units of M. Its top eigenvalue is at most 1.785. When Q≥1.5M, every entry is at most 2Q/3. At fixed sum the extreme vectors now have entries (2Q/3,Q/3,0,0) up to permutation. The same endpoint is below 1.2Q.

Let S_f be regular squared evaluations, using multiplicity 10 on opening 80 in the r=5 case and one elsewhere. Put T_f=S_f+(Σ_other S)/25. Let D_E denote the sum over E of 7/4 times the quartet energies, A=1432804, and d the variance ratio. The two bounds needed for the operator before the common binary allowance are

    (7/4) max_f T_f + d min(D_E+hA, limit(P)),
    (6/5) Σ_f S_f + (24/35) d z (D_E+hA),

taking their maximum. Here P=10 when r=5 and P=0 otherwise, z=10/9 or 1 respectively and limit is as in nswap. The second coefficient is (6/5)/(7/4). To verify the simultaneous minimum in the first bound, first omit the extra weight and use the frequency block traces directly, adding d(D_E+hA) in the first alternative and using z=1 in the second. This suffices if D_E+hA≤limit(P). In the other case split the mixed row via the squared-norm inequality of nswap. The exceptional-only matrix after splitting has operator bound d limit(P), and a trace-based quartet bound with factor d z. One needs the operator bound for the **first alternative** before taking the maximum. Here is an explicit justification.

Normalize the exceptional frequency evaluation matrices by √(4A/7), omitting d for now. They are bounded entrywise in absolute value by the two rows of

    J = ((1,1,√z),(1,1,0)).

Each entry's sum of squares over the quartet is at most the corresponding squared entry of J by suffixcap. For any distinguished frequency let R be its absolute matrix. In the first alternative the normalized exceptional contribution is bounded by

    ‖R‖² + (1/25) Σ_{ij} (J_{ij}²−R_{ij}²).

This is at most ‖J‖². To see it, choose a nonnegative unit vector u on the two outputs attaining ‖Rᵀu‖=‖R‖. If both entries are at least 1/5 then expanding the diagonal terms alone gives the necessary difference in ‖Jᵀu‖²−‖Rᵀu‖². Otherwise the bound is at most (√(2+z)+√2/5)²+(4+z)/25 <4.5≤‖J‖², since z=10/9. This proves the desired first alternative after the factor 7/4 and the normalization are restored. For the second use the quartet trace bound summed over all entries with the extra z. For r=4 the direct trace alternative suffices, since D_E+hA≤5A=limit(0). In particular the F partner of opening 109 enters once in its original Jensen list.

## Regular spectral prices

For T_f take q=25, and for the unweighted quartet sum take q=1. Use the normalized real and imaginary coordinates of projection.md on the four frequencies, scaling the three undistinguished pairs by 1/√q. Before this scaling the eight real rows are orthogonal with squared length 112. On the whole quartet the deterministic image norm of any logical input of magnitude ≤1 is at most 114 by scaling suffixcap's 818745 bound by 1/64 and taking a square root. In particular the mean −1/2 has norm ≤57. At q=25 and a distinguished frequency other than ±1 use norm ≤21, since 17²+57²/25<21². A forced zero increases either bound by at most two. Thus gg(c,m,r,q) follows from Gaussian integration of the uniform grid at slope r/c, with two full and six attenuated coordinates. For the partial-grid cells of nshift or ntiny the unconstrained entries cost at most √(112·30·64)≤465 in transformed norm, and the known mean costs at most 60. Apply their same split at 26000.

Use the exact conditioning of ncurve and nswap for the remaining terms. The centered middle shifts from ncurve have whole-quartet norm ≤114u by the deterministic magnitude calculation, so their Gaussian price in cl uses the same shift with the extra three log terms for the six attenuated dimensions. The quadratic denominators 16605 and 48299 enlarge those of ncurve. At affected low alone use gg with r=1, and at both affected use gg with r=8 plus .01 for the low term. For the affected middle, the log linear cost at vector w in unscaled quartet coordinates is at most the mean term plus

    38080 ‖w‖²/4 + 114·1.51 ‖w‖.

This follows from the orientation argument of nfixed, using the bound 114 by duality on the sum of absolute scalar slopes. Replace the second term by (v−38080) ‖w‖²/4+(114·1.51)²/(v−38080), then integrate to get aff. At q=25 ordinary Hölder between the four frequencies gives the additional option with denominator floor(25a/28). All these are marginal estimates. In particular the joint low and middle replica expansion can still use different Gaussian vectors for their two positive tests, since its 32 sites are distinct.

For the high group the squared mean and rounding bounds, including those on the sign-column traces, only use the deterministic 114 bound and are unchanged for the whole quartet. The transformed scalar covariance gives 1592 on sixteen coordinates, 1592/q on the other 48, in the doubled units of ncurve. After adding a positive covariance of fixed trace, the determinant increases most if the extra trace is placed on a largest coordinate. This follows either by its trace-power series or by factoring the diagonal determinant and bounding the remaining positive matrix's trace using the largest inverse entry. Use the largest resulting eigenvalue for the exterior shift. This proves ph with its additional 48-coordinate log term. The later sign integration, earlier Jensen list, grade split and residual allowances are otherwise unchanged. In the extra partner price a copied fresh grid has slope 10/(c−a). The script uses c−a>55000.

## Counting

At knot b let z₂=min(112·224 r b,rA), z₁=min(z₂,limit(P)−hA). The sum of D_E over 64 distinguished frequencies is at most db=4·112·224 r b. The sum over the 16 quartets is at most db/4. Apply the chord of ncurve on min(D_E,z₁) in the first alternative at exponent 4/(7c). Charge the ±1 representative separately at full price. For the second alternative use D_E≤z₂ and the chord with coefficient at least (24/35)d times 4/(7c). Rounding the regular denominator down to floor(35c/24) is conservative. Thus lines sums both sets of positive tests, with 63 and 16 as in its formula. Charge all binary terms separately as in nswap.

Apply the same normalized maximum test Y, spectral and energy ceilings, paired recurrence, arm choices and endpoint envelope as in nswap. Only the weighted operator term in this maximum changes, using its new slope 7c/4 and the sum of the preceding terms. The unweighted calculation includes the ntiny boundary errors separately. The joint calculation retains all original H₀ hits at their full deterministic cost. Its earlier test maximum and overflow calculation use nprior in place of nweighted, including its slope table. All bin-failure probabilities and independence from the unrestricted L1 point needed in nswapjoint hold with this replacement. The restriction at the global tilt is fixed before optimizing the local tilt ratio. No weighted estimate is applied to the auxiliary overflow before restricting to the common good measure.
