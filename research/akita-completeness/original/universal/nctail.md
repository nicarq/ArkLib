# Extension to higher radii and exponential prices

Use ncount.md with the original mixed rows of nswap and the paired quartet estimate, without ntiny substitutions. This uses the very same normalized earlier comparison as nblocks up to additional local good indicators. The earlier exclusions for the one-pair comparisons incl. O₁ interior and damping have total cost at most 2⁻¹⁵⁸. There is no need to restrict the endpoint to handle row 65. Use ncap.py with the corrected nquart bound at 33000 on the original bounded event, instead of the restriction at 20000. Its additional cost through L1, including densities and all local unweighted comparison failures, is at most 2⁻¹⁵²·²⁸. The separate nprice union at 33000 alone only gives 141.79 bits. Use the cap 1,008,000,000 and knots n=9000,9500,…,32000 in the excess proof, with q=1,…,149 in the outer conditional quantile. Use nctail.py with ncall.py and ncmoment.py.

## Endpoint quantiles

Use mark 107 for the deterministic upper bound on the entire endpoint space. At mark m≤106 use the same threshold optimization as ncount with an additional 2·2^(m−110) nats in its numerator. On the good-slope submeasure the failure bound then decreases from 2⁻ᵐ to 2⁻ᵐ exp(−2·2^(m−110)). The removed slope failures have total measure <2⁻¹¹⁰. Thus adding them back in the failure probability at every such m still gives ≤2⁻ᵐ by 1−exp(−2x)≥x for 0≤x≤1/16. No fixed bad-slope charge is needed, because the estimates at a fixed endpoint in ncount themselves have no slope premise.

The printed tail prices concern the unnormalized reached probability of each exceedance, adding 2⁻¹⁴⁵ for the earlier errors. They are for one prospective tuple. Include L2 stopping separately.

## Moments

Use a further common restriction S≤costs[149][m−1]/4 where m is the first successful endpoint mark. Its extra cost on the original measure is at most 1.10·2⁻¹⁴⁹, so still within the quoted 2⁻¹⁴⁵ total when added to the two previous charges. Additional restrictions are allowed freely. This need not preserve any conditional freshness.

At fixed m and normalized endpoint law the cost table U[q,m]=costs[q][m−1]/4 gives upper quantiles of S, each with probability of exceedance at most 2⁻ᑫ. This statement applies pointwise in the endpoint. Move the whole probability to the upper ends of the indicated bands, adding mass from zero if the measure is deficient. Use mass 2⁻ᑫ at q=1,…,148 and 2⁻¹⁴⁸ at q=149. Since the table increases on both axes, the same operation applies to the endpoint marks with masses 2⁻ᵐ at m=1,…,106 and 2⁻¹⁰⁶ at m=107. This is twice summation by parts on bounded tests. Multiplication by 1.10 restores the original normalization in the upper comparison. The moment lines are upper bounds on log₂ E[1_retained 2^(s S/10¹²)]. The common restriction can be intersected with nblocks and nquart before using their bounds as well, retaining their respective additional error budgets.

## Shift the radius

For R in 11500, 12000, 13000 or 14000 put S_R=Σ_j a_j(Nⱼ²−R²)₊ with the same weights and pair conventions as ncount. Run ncradii.py in place of nctail with the same dependencies. It simply replaces the basal square in the positive-part argument and uses n≥R. The upper cap 1,008,000,000 is still conservative. The common restriction for the moment may depend on R, so if several moment tables are used together, charge the extra 1.10·2⁻¹⁴⁹ once per distinct R. The radius-33000 restriction is common to all.

    R              11500   12000   13000   14000
    S_R>10·10⁹     39.53   42.77   50.50   58.24
    S_R>20·10⁹     46.00   49.68   57.46   65.13
    S_R>35·10⁹     53.46   57.38   64.76   72.46
    S_R>60·10⁹     63.21   66.67   74.36   81.46
    S_R>100·10⁹    78.46   81.46   88.38   94.99
    S_R>160·10⁹    98.45  101.02  106.64  112.46

These are the unweighted −log₂ lower bounds before L2 stopping. For the unweighted joint price at fixed M band, use ncjoint.py with R=11500 or 12000 following the joint calculation of nholder.md on γ=1. The cap section there is replaced by radius_mass, the upper integral of a call at n<a divided by a²−n², minimized at each conditional knot. This latter calculation uses the normalized measure, with the 1.10 factor and omitted costs separate. On the explicit M bands the bound requires no extra quantile removal.
