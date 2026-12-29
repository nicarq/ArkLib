# Arbitrarily dependent native readings in the first two low planes

Use the reached [coefficient experiment](../Challenge.lean) with a fixed request and a fixed passing first root mask. A block of 2,560 native ring elements is active if at least one element is nonzero. Each active T₀ product separately is uniform before observing setup data, by the unit argument of [marginal.md](marginal.md). This holds even when the entire setup prefix is determined by the collection of products.

For each source column c of X₁ count the rows b such that

    16768 ≤ 256b+c < 28032
    floor((256b+c−16768)/11) is active.

Let n be any common even lower bound on those counts, from 0 through 44. Take the 32 slopes i·10⁻⁸ and the first two response planes plus opening of [earlytrace.md](earlytrace.md). The log moment there is bounded by grid(n)[i] in [singlegrid.py](singlegrid.py). When n=0 charge the two-plane ceiling. When n>0 the proof needs only the individual marginals of n active slots, which may come from different native indices in every column. It has no joint rank or lift hypothesis. The X₁ energy exclusion, high digit and remainder of C are as in [generaltrace.md](generaltrace.md). In particular this gives the bins in [rankslope.md](rankslope.md). Use bin 100 there with the unconditional ceiling.

## An avoidance estimate for colex

For a prospective stride mask let A be its support, uniform among the first 2⁹⁸ colex subsets of size 31. If S is any subset of [0,123), then

    Pr[A ∩ S = ∅] ≤ .759^|S|.

Indeed move S to the last |S| positions in [0,123), obtaining T. On supports avoiding S, replace the elements of T∖S by their partners under a fixed bijection to S∖T, leaving all others alone. Every replacement decreases the index. This is an injection into the supports in the same prefix avoiding T. For T the count in a cylinder with free prefix [0,b), k free choices and forced positions F is zero if F intersects T, and binom(b−|T∩[0,b)|,k) otherwise. The checker uses the exact 30 cylinders from [certificate.py](../l3/certificate.py) for every cardinality.

For n independent masks let Kᵢ count the hits at tap i. For every nonnegative nonincreasing function u on the hit counts,

    E ∏_{i∈S} u(Kᵢ) ≤ (E u(Bin(n,.241)))^|S|.

Expose the masks one at a time. Given hit counts k before one step, write each factor as u(k+1)+(u(k)−u(k+1))·1_miss. All terms in the product expansion have nonnegative coefficients. The avoidance estimate bounds their expectation by the independent Bernoulli comparison for that step. The resulting function of k is again nonnegative and nonincreasing. Iterate backwards. It suffices that u be nonincreasing up to n, extending it constantly beyond n.

[AkitaOriginal.Avoidance.colex_bound](../Avoidance.lean) proves the product assertion with the independent comparison expressed by iterating the Bernoulli averaging operator. It assumes the initial segment property and the terminal interval counts. The injection and the passage from interval counts to all subsets are included in the Lean proof. The numerical counts, evaluations of the finite binomial sums and the application below are separate.

## Reducing n rows to one marginal

As in earlytrace.md use 32,768 blocks, each with 16 outputs. Work on one block and expand in Fourier characters modulo 256, taking absolute coefficients. At fixed setup and frequency tuple average the independent L1 masks first. Write φᵢ for the real characteristic from the i-th chosen row. The other rows, even if they depend on all the chosen setup values, cost modulus at most one. Then

    E ∏ᵢ |φᵢ| ≤ (1/n) Σᵢ E φᵢⁿ.

Each term uses only one uniform product. Since n is even, one can replace its law by the full binary grid at density η²⁰⁴⁸ with η=2³²/(2³²−99). The n-th power is the characteristic using the sum of n independent prospective masks on this same grid. This calculation applies after passing to the prospective law at L1, at cost 1.000000002. The two factors together fit log cost .0001. It would be incorrect to condition on all the other products before making the grid comparison.

Conditional on these mask sums, integrate the grid. The 16 outputs use disjoint original words. The calculation in [generaltrace.md](generaltrace.md) charges at least 80 taps per output, with tap bound

    exp(−.00149 min(120,dist(hb,256ℤ)²)),

for harmonic h and signed tap sum b. This bound on the product of characteristic moduli already takes account of multiple eligible letters in the same word. Apply Hölder in the masks with 16 equal weights. For each output it remains to bound the mean product over taps with the exponent multiplied by 16. Write G(r)=exp(−.02384 min(120,dist(r,256ℤ)²)).

Conditional on all supports, the sign averages factor over taps. For k hits the factor is

    f(k)=2^(−k) Σ_{j=0}^k binom(k,j) G(h(k−2j)).

Keep 75 eligible taps in [0,123). Apply the avoidance estimate to u(k)=max_{k≤r≤n} f(r). This gives the 75th power in exposure. The monotone envelope is needed because sign cancellation can increase the price.

For a second bound hold all but one mask fixed and retain 80 eligible taps. Give each hit of that final mask a positive weight 1/2. Extend its signed support sum to all choices of absent, positive or negative at each tap. Each eligible tap costs at most

    B=max_{r mod 256} [G(r)+(G(r+h)+G(r−h))/2].

Each other tap costs two. Divide by 2¹²⁹·2⁻³¹ to get B⁸⁰/2⁵⁰. This estimate is useful near the parity frequency, where an even number of hits could have cost one.

Use an upper sixteenth root of the smaller bound, verifying the root by integer powers. Sum with the absolute coefficients from genc.coeff at slopes x and 2x, where x=32768 i·10⁻⁸, with multiplicities four and twelve. The independent L1 opening point is integrated as in earlytrace.md. All mask sums and grid replacements in this argument belong solely to the comparison.
