# First-passing sensitivity on the honest product

Use the experiment and four theorem references of `sensitivity.md`. This note is independent of the four-row example. Its conditional identities hold for every fixed request, every reached prefix and the original attempts. It supplies variance and moment targets for equation (154), without asserting they are satisfied. Run `python3 -B nonce.py` for exact threshold checks and small exhaustive controls.

## Updating a single proposal

After fixing a prefix let p be its one-attempt success probability, q=1−p and N=4096. Represent each attempt by one product coordinate containing its entire independent draw. The observable is in an interval of length B and depends only on the first success, its index and continuing coins, or the exhaustion default. Independent future randomness can be reserved and held fixed. Rejected values must not otherwise enter the observable. This is exactly the early fresh-label representation in `carry/argument.md` and the conditional experiment of `refs/akita.txt` (149)–(154).

Let K be the number of failures before the first success, truncated at N. With the other draws held fixed, resampling position i≤K can change the result only if the new draw succeeds. Resampling the first success may always matter. No later position has an effect. Thus for the sum of positive squared resampling changes over these N coordinates,

    V₊ ≤ B²(1+pK),    Pr(pK≥t) ≤ exp(−t)    for t>0.

Indeed for p>0 the tail is zero beyond pN and otherwise at most q^ceil(t/p). At p=0 it vanishes. Integrating powers, E V₊^l ≤ B^(2l) Σ_{j=0}^l binom(l,j) j! ≤ e l! B^(2l). Even when the prefix is random, the same estimate holds conditionally, hence also after integration. For several stages use the triangle inequality on the l-norm of their nonnegative proxies. Unreached stages have zero updates. These coarse bounds remove a factor N, but do not by themselves establish a small tail.

There is a more precise product variance calculation. Conditional on reaching the ith position and on all later coordinates, let W be the score obtained by proceeding past i. Let μᵢ and σᵢ² be the conditional mean and variance of the score at an ith success. Integrating coordinate i gives variance

    pσᵢ² + pq(μᵢ−W)² ≤ p B².

This is at most p times the expected squared difference between the successful score and W. Because the reach weight is q^(i−1), the sum of expected coordinate variances is at most (1−q^N)B². Where the branch scores do not depend on later candidate coordinates, integrate over W with its actual suffix law. If the successful score law is index-independent with mean μ and variance σ² and the default is d, then

    J_nonce = (1+q)(1−q^N)σ² + Np q^N ((μ−d)²−σ²).

This follows by inserting E(μ−W)²=(1−q^(N−i))σ²+q^(N−i)(μ−d)² in the preceding equality. It extends to a default defined by independent continuation by holding that continuation fixed. In particular for the failure indicator the exact charge is Np q^N. For varying p over reached histories, extend q^N by zero elsewhere. Concavity of x↦N x(1−x^(1/N)) gives total nonce charge at most Nξ(1−ξ^(1/N)) ≤ −ξ log ξ with ξ the actual left side of (154). This is a consequence of ξ, not an independent proof of a bound on ξ.

## Resampling an earlier coordinate

Two histories h,h' can use matched future draws indexed by stage and attempt. Let d be the probability exactly one of the two acceptance predicates succeeds on the same fresh draw and s the probability at least one succeeds. Until the first union success both reject. Hence

    Pr(first differing pass index) = d C_N(s),
    C_N(s) = Σ_{i=0}^{N−1}(1−s)^i ≤ min(N,1/s)   for s>0.

Use C_N(0)=N with d=0. The formula includes one search exhausting when the other succeeds. For branch scores in one interval of length B, write Dᵢ for their squared difference conditional only on using draw i as a common success, with the actual downstream continuation coupled. Equivalently use the indicator of both successes in the unconditional expectation over a fresh pair. Then

    E (F−F')² ≤ B²d C_N(s)
      + Σᵢ(1−s)^(i−1) E[1_{both pass} Dᵢ]
      + (1−s)^N E[(default−default')²].

Here the middle terms use the unconditional indicator convention. The equality of the first indices does not guarantee equal scores. In particular a shared change to setup can change every later witness even along the matched branch. The preceding bound can be iterated at the next search with the resulting actual pair of prefixes. It uses neither independence of repeated setup reads nor a density ratio on the rejected tapes. For conditional expectation observables Jensen is also available after coupling.

When both individual rejection probabilities are ≤β<1, the index disagreement is at most 2β. Indeed each passing predicate fails on its first draw with probability ≤β, and different indices require a first rejection on at least one side. For a pure setup-word change the L₀ responses do not change at all with matched masks. The L₁ and L₂ uniform raw loss bounds in `pooledcost/guards.md` and `carry/argument.md` give combined index-disagreement probability below .00944, before using any additional shared-history information. This avoids a factor of 4096. A .00944 payment independently charged over millions of setup words would still be much too expensive. On the six high bands of `sensitivity.md` the true index discrepancy is zero.

## Concentrate the one-attempt probability

Use the full earlier product, including the shared setup, actual selected candidates and independent continuation coordinates. Consider A equal to the one-attempt L₃ pass probability at the resulting prefix, setting A=1 on every earlier stop. Write θ=EA. Thus the desired cost is exactly E(1−A)^N. No fresh L₃ nonce has to be exposed. For two positive pass probabilities u,v the sensitivity of the exhaustion probability is at most

    |(1−u)^N − (1−v)^N| ≤ (1−1/N)^(N−1) |log u − log v|.

This is the maximum of Np(1−p)^(N−1) on [0,1], below .368 here. At zero use the direct finite difference or the union coupling. This bound discounts large absolute perturbations when the pass probability remains substantial.

For 0<θ≤1, let V≥Var(A), decreasing V to θ(1−θ) if larger. Put a=1−θ−V/θ. Then

    E(1−A)^N ≤ [V + θ² a^N]/[V+θ²].                         (1)

To prove it interpolate x^N by the quadratic agreeing in value and derivative at a and in value at 1. The coefficient on (x−a)² is nonnegative. It dominates throughout [0,1] because the integral Taylor remainder divided by (x−a)² is nondecreasing in x for N≥2. Its expectation increases with the variance at fixed mean. At variance V use the two-atom law on a and 1 with mass V/(V+θ²) at 1. It has mean 1−θ and attains the displayed right side. In applying (1) one may replace a^N by (1−θ)^N to obtain a simple monotone upper.

For illustration, the following separate conditions each suffice for ξ₃≤.004 if θ≥.5. They are numerical targets on the actual selected-prefix product. None has been established here.

* Product Efron–Stein with J(A)≤.001 gives ξ₃<.0039841 by (1), or the looser monotone upper.
* Moment Efron–Stein with ‖√V₊(−A)‖₁₂≤.056 suffices. Apply the supplied p=12 theorem to −A, charge (1−.005)^4096 on A≥.005, and use Markov at .495 on the rest.
* Warnke on −A with squared effective radii summing to at most .0219 and additive defect ≤.0002 also suffices at that same threshold.

These estimates respect the order of the retry power in Theorem 10.9. The raw-column obstruction does not automatically transfer to the smoother observable A. Controlling its mean and its matched-branch squared changes is the remaining substantive task.
