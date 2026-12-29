# Sharing the L2 mask probability with the image allowance

This lemma uses the actual weak-lift experiment in mixedpair, phasegain and ngrade. It changes the analysis of the residual image allowance only. A prospective tuple ξ means one L2 proposal before stopping. Use the identical means in N₊, ordinary opening split, earlier exclusions and image law as in those notes. The pricing of one attempt in this section concerns the ordinary endpoint. It adds no observation, search or test to the protocol.

## A rank computed before integrating images

Fix a mask grade, an M band and a nonnegative score X on the prospective tuple and the earlier X₂ array with the indicated eleven cells per pair set to means. These choices and all numerical parameters on that branch must be fixed before viewing any images. For the tables X is S in ngrade. Let A be the prospective event of this grade, with overlap restrictions, and membership in the M band. It does not require passage. At the full X₂ define

    p_h(x) = Pr_{ξ′}(A(h,ξ′) and X(h,ξ′) ≥ x),   R = p_h(X(h,ξ)).

Here h denotes the history specifying the mean-substituted array. The average over ξ′ is a mathematical count in the unfiltered colex law of StockSampler.masks. On A one has R>0. The bound

    Pr_ξ(A and R≤v | full X₂, T₂, image pads) ≤ v

holds for every v≥0. Indeed the conditioning leaves ξ independent. If any qualifying score exists, take the smallest one. Its upper tail contains the event, with probability at most v. No independence of X₂ from T₂ is needed. The inequality persists after charging the fresh-proposal factor for L2, applied once to the whole estimate.

Use the residual functions L and group tilts A_g of adapt. Distinguish A_g from the mask event A. Set

    d₀ = Σ_g 1/A_g,    H₀ = Σ_g (Σ_{j in g} H_j)/A_g,
    L₀ = Σ_j L_j,       I = H₀ + d₀·u.

On the ordinary branch of adapt, the retained residuals satisfy

    E[1_cut 2^((L₀−H₀)/d₀)] ≤ 1.03.

This follows by Hölder using 1/(d₀ A_g) and dropping all unrelated indicators on each group. The image pad randomness is chosen independently of ξ, with structural rows and all actual T₂ fixed before ξ. The bound is marginal through the true earlier proposal law, as required for adapt. Pay all common image projection and padding failures on bounded events.

On A enforce

    L₀ ≤ I + d₀ log₂ R.

Failure costs at most 1.03·2^(−u) before stopping. Conditional on the actual setup and the pads, it requires R < 2^((L₀−H₀)/d₀−u), so this follows from the two estimates above. This is a separate probability allowance for every distinct schedule and band on which this rule is used. It is independent of the number of score thresholds and does not require a rounded quantile. One may also take the rank of a larger mask event than A at fixed score, for example a grade test with other restrictions dropped.

Now the response integral of adapt at its ordinary tilt B receives the extra multiplier

    R^c,    c = B d₀.

After using the residual inequality, all indicators reading residual images can again be dropped. In particular, the fresh high image expectation is the same upper comparison since R is pre-image measurable. On the response comparison R uses neither the varied late source digits nor the L2 point. It can be held through the actual donor and opening integrations just as M in ngrade. The definition of R uses each full X₂ *only through* the mean-substituted h. One must preserve that definition when comparing proposals, even on the extended grids. No assertion about the distribution of R after the image substitutions is needed.

## Powers of conditional tail probabilities

Let b be the preceding grade threshold. Take the two covering tests G on 23…28 and 24…29 with prior caps d_s=10·2⁻ᵇ and 5·2⁻ᵇ if b>0, or a single full test with d_s=1 if b=0. In this calculation use a disjoint assignment on overlaps, the same assignment as for the cut in ngrade. One can run the residual comparison separately on these two events, charging **two** residual allowances. In the following p_h and R use that side's event, with the *uncut* grade, band and overlap assignment. Put d=Σ_s d_s. All pretrim errors are charged to the original bounded event, before using any tilted upper estimates.

At fixed side write p̃_h(x)=p_h(x)/d_s. For a≥1 and threshold x let Q(x) be the integral of p̃_h(x)^a under the held comparison ν in ngrade, including the independent unrestricted L1 endpoint. The restriction from ngradecut at fixed endpoint mark is an *upper* cutoff S≤κ. For the momentary definition of Q do not impose this cutoff yet. At fixed history and on the mask event with S≥x,

    R/d_s ≤ p̃_h(x).

Consequently the upper mass of that tail under the normalized mask measure 1_A dξ/d_s multiplied by (R/d_s)^(a−1) is bounded by Q(x). If the S cutoff is imposed, use the uncut Q up to κ and zero beyond κ. This avoids replacing a rank computed before trimming by a potentially smaller one.

Take a=8/g, g in {5,6,7}. For a given k and B knot, bound the Lᵃ(ν) norm of the conditional mask probability of exceeding n or of the mask-averaged capped positive part at n. Use the exact test Y in ngrade. The functions point(i) and the ratio subdivision are unchanged except for dividing by Y^(1/a) and extending the search through i≥648a. Above the last index the trivial bound times 2⁻¹⁶² suffices. On the tested intervals use probs(⌊lo·g/8⌋) as the upper dyadic reciprocal, in units 2⁻²⁵⁶. Multiply by 1.04≥1.04^(1/a), using ∫Y dν≤1.04. The normalization for the grade uses the same choices of mask-row dilation and factor d_s^(−1/R₀) as ngrade, where R₀ is a selected integer dilation, distinct from R. This gives npowerbase in units 2⁻¹⁹². Choices of dilation can be minimized separately for each Lᵃ norm. All earlier comparisons are still used on the separate linear integrals of the Y tests, never on products of dependent Y's.

For the M bound with lower endpoint n use Minkowski over k. Each conditional Lᵃ norm bound at a fixed L1 endpoint is raised to a before the endpoint averaging of ngradetail.limit. It can then be raised to 1/a, summed over k and the sum raised to a. Thus the result M[n] of npower.table bounds Q(0) even before S clipping. The same proof applies to a larger event imposing only the lower endpoint n.

For the S quantiles fix the L1 endpoint again. Let z_h be the normalized conditional probability of the event A with S>x on that side. Thus 0≤z_h≤1. Suppose Z=∫z_h^a dν ≥2⁻ʲ. Test the original event with extra density z_h^(a−1)/Z. This is a probability measure on that event using dξ/d_s and ν. For any capped excess C_k, if U_k bounds the Lᵃ norm of its conditional mask integral on G/d_s, Hölder shows

    E_test C_k ≤ Z^(−1/a) U_k ≤ 2^(j/a) U_k.

Indeed the other factor is the conjugate norm of z_h^(a−1), equal to Z^((a−1)/a). This proof includes every dependence through the mask event. Therefore use ncount and ncjoint at q=⌈jg/8⌉ to upper bound the conditional mean of 4S on the event. A strict exceedance of that ceiling has Z≤2⁻ʲ. Apply at j=1,…,⌊149·8/g⌋ and use the hard cutoff of ngradecut for the remaining tail. This is npower.trim. Its running maxima, summation over endpoint marks and decreasing-mass allocation are the same as ngradecut, with 384 instead of 256 bits of dyadic storage. The factor d_s^a is restored after the normalized estimate. Summing the two output masses over s and taking the logarithm gives J in bits, rounded upward to hundredths.

## Insertion into the opening split

Choose g with c≥t(a−1), t as in ngrade. Take α≥0 and s≥10¹²α/t. Transfer the multiplier R^(t(a−1)) into the held factors, so their integrated density has the extra R^(a−1) in addition to 1_A 2^(sS/10¹²). Their common upper log is exactly J from npower. The remaining R^Δ is at most d^Δ, where Δ=c−t(a−1). The unheld phase estimate still gives d^(1−t). Thus the main price for the band, before outside comparisons and the residual allowances, is

    2^(−E+tJ) d^(1−t+Δ).

The normalization and first-passing factors of ngrade apply unchanged. The S cut is the *same* upper cut charged there. No new S cut or altered protocol attempt is involved. Use the actual residual allowance u in E. Changing the tilt or band changes the number of allowances unless another simultaneous proof is supplied.

For interpolation at smaller powers one may combine any two J estimates by log convexity in the pair (a,s), taking the power-one case from ngradecut. This uses the same definition of R throughout and the same disjoint assignment. Indeed the weighted integrals are linear in the measure on (sides, histories, endpoint, masks), and the integrands are exponentials affine in (a,s). The expression E in the insertion must correspond to the actual chosen schedule.

Optionally shift a fraction θ of the radius event or S exponential to the unheld terms. Write τ=1−t−θ>0. Apply endpoint integration of phasegain on the unheld rows, dropping all restrictions except those needed for the endpoint price. All masks, events A and S and the phase are fixed there. Use Hölder on the remaining earlier measure, with total outer weights τ for phase and θ for the unweighted true prior mass or moment. On the phase side retain only the mask grade of mass ≤d and use phasegain with τ in place of .30. On the other side retain A, using the normalized true unweighted integral. For example if all of the S exponential remains in J and H is the true upper log for M>n on this bin from ngradecut, the replacement for the displayed main price is

    2^(−E(τ)+tJ+θH) d^(τ+Δ).

The above statements use the unrestricted L2 endpoint. They do not require the auxiliary insertion on the bad endpoint branch of divisor.

## Checks

Reproduce the ngrade and ngradecut prerequisites first. With the same PYTHONPATH, run

    python3 -B npowerbase.py 29-1 29-2 29-4 29-10 23-2 23-4 23-6 23-8 23-12
    python3 -B npower.py 0 12 26 35 45 55 70 80 90 100 110 120 140

The first script creates the per-test Lᵃ tables, the second emits npower-b-g.json in the row order of ngradecut, with columns indexed by npower.slopes. Columns now extend through 10000 with a nonuniform spacing after 3000. For g=8 use the original ngradecut rows only at their stated slopes. These are upper bounds on log₂ integrals, not probability exponents. The rounding of the fractional powers in the second script uses only integer arithmetic. In units of 2⁻³⁸⁴, an upper bound for x raised to n/d is obtained by rounding up xⁿ·2^(384d), then taking the ceiling integer d-th root. Newton iteration starts above the root, descends while possible and checks the resulting integer by powering.

For b=0, g=6, slope 500, the 19…20k and 25…26k bands have J at most −21.02 and 25.11 respectively. At power one the corresponding entries were −.54 and 53.51. The nonrandom tilt requirement is c≥t/3 for this example. When that fails, interpolate or use a different g. These sample improvements alone do not close the L3 bound.
