# A lower tail for a pair of middle cells

Take any two prospective L2 response cells. In **each** cell fix four distinct contributing mask rows whose four packed inputs have the joint distribution of four independent Stock.pack images of 128 independent uniform digits in [−8,7]. The rows may differ between cells. The other inputs may have an arbitrary joint distribution with those planes. Require that the L2 proposal is fresh and independent of all these inputs. Use the full [Stock.laterMask](../StockSampler.lean) distribution, including its truncated colex support law. No independence between the two response cells is needed.

For the integer response z define

    f(z) = (((⌊(z+8)/16⌋+8) mod 16)−8)².

In a response cell let M be the energy after packing its middle radix-16 digits. Use the periodic extension above even outside the range test. On a pass this agrees with [Stock.next_two_plane](../ColumnLayout.lean), since the admitted interval [−2184,1911] fits the representative range. Then

    E[(21.5 − M/224)²] < 55.508722,
    Pr[M₁ + M₂ ≤ 3700] < .316603.

The second bound also applies to the intersection with L2 success. It makes no assertion on the conditional law given success. On a submeasure of input mass dominated by C times the stated grid marginal, multiply the bound by C. Such domination need only hold separately in the two halves for the same submeasure before the proposal. Indeed the proof estimates a nonnegative function of each half separately. The independence of the proposal still matters.

## Proof

Write wᵢ=1 when 4 divides i, and 2 otherwise. [Stock.pack](../StockSource.lean) gives M=Σᵢ wᵢ f(zᵢ), since every packed pair replaces (x,y) by (x+y,y−x) up to signs. The sums of weights and squared weights are 224 and 416. Let g=21.5−f. Its mean on the 256 residues is zero. For h=g,g² let

    cₕ(t) = 1/256 Σ_{z=0}^{255} h(z) exp(−2πit(z+1/2)/256).

The coefficients are real by reflection in −1/2. Group their absolute values by d=min(t mod 128,−t mod 128), with residues in [0,127]. Denote these 65 sums by A_d for g and B_d for g².

For i≠j consider a joint character of zᵢ,zⱼ with frequencies t,u and corresponding folded indices d,e. Fix all inputs, the four support sets, and all other masks. The phase due to the other masks has modulus one. Average over the independent signs of the four selected masks. By the negacyclic response formula the absolute value becomes a product over rows and their selected positions s of

    |cos(2π(d X_{i−s} ± e X_{j−s})/256)|,

where X is the row's packed input, subscripts are modulo 128, and the signs include the negacyclic wraps and the folded frequencies. Folding works since the inputs are integers and an added multiple of π preserves the absolute cosine. The bound no longer depends on the values contributed by the other rows. Thus we average this nonnegative quantity against the marginal grid, without conditioning that grid on those rows. The four independent planes and four independent supports now give the fourth power of a one-row bound.

For fixed support in one row, each underlying digit enters at most two packed positions. Each position enters at most twice in the product, once per translation. [ThirdDeficit.overlap](../ThirdDeficitLaw.lean) checks this number of reads for the actual packing and [shared_pair](../ThirdDeficitLaw.lean) checks the formula in the shared case. The expectation of the product is bounded by the product of the L⁴ norms of its factors. To see this, integrate the independent digits one at a time, applying Hölder with exponent four to the at most four factors that use each digit, padding with ones. Each factor is replaced by its conditional fourth norm, so these integrations give its full fourth norm in the end.

For a list of coefficients l on independent uniform digits put

    D(r) = |1/16 Σ_{a=−8}^7 cos(2πr(a+1/2)/128)|,
    N(l) = ((3 + 4 ∏_{k∈l} D(k) + ∏_{k∈l} D(2k))/8)^(1/4).

This bounds the fourth norm of the absolute cosine at frequency 2π/256 of their linear combination. Expand cos⁴ and bound each characteristic function by its modulus, using symmetry of the centered digit. The signs of independent coefficients do not affect this bound.

At a given position s, the pair of packed inputs uses one or two digits per member. In cases 11, 12, 21, 22 use respectively

    a=N(d,e), b=N(d,e,e), c=N(d,d,e),
    v=max(N(d,d,e,e),N(d+e,d−e)).

Only the last case can share digits. Its second option covers two distinct members of the same packed pair, including either relative sign. For a single-coordinate character take e=0 and a dummy distinct second coordinate.

Over all 128 positions each translation has 32 one-digit members. If there are m positions of type 11 the counts are m, 32−m, 32−m and 64+m. Thus the sum of these majorants is bounded by

    T=max(32a+96v,32b+32c+64v).

Write L and H for the smallest and largest of the four majorants. Decompose colex ranks [0,2⁹⁸) into cylinders by repeatedly removing the largest complete initial segment of k-subsets of [0,n). Specifically at each step choose the largest n with binom(n,k) no larger than the remaining count. This gives a cylinder of that size with 31−k fixed members and k uniform distinct members of [0,n). In the remainder the next fixed member is n, and k decreases by one. This recursion is exactly [Stock.unrank](../StockSampler.lean). The checker starts at k=31 and checks that the counts exhaust the original rank interval.

For each cylinder bound the forced factors by H. The mean of the optional majorants is at most min(H,(T−(128−n)L)/n), since every omitted majorant is at least L. The mean of a product of k distinct members is bounded by this arithmetic mean to power k, by Maclaurin's inequality. Hence an upper bound for the joint character is

    R(d,e) = [Σ_{n,k} binom(n,k) 2⁻⁹⁸ H^(31−k)
                   min(H,(T−(128−n)L)/n)^k]⁴.

Use one common table of majorants in T, L and H, including all rounding. The subtraction concerns the omitted entries of that table.

Fourier inversion and the triangle inequality thus bound E[g(zᵢ)g(zⱼ)] for i≠j by Σ A_d A_e R(d,e) <52.317799. They bound E[g(zᵢ)²] by Σ B_d R(d,0) <437.192199. The weighted second moment takes the latter bound with weight 416/224² and the former otherwise, giving the first claim. By convexity the squared deficit of the average of two halves obeys the same expectation bound. On the indicated event it is at least (21.5−3700/448)². Markov gives the result.

Run `python3 -B middledeficit.py`. The checker computes cosines on the 512-grid by reflection and the positive half-angle identity with both endpoints rounded out on a 10⁻¹⁸ grid. It uses integer square roots and outward rounding on the majorants, and rational arithmetic for the final totals. This is a conditional lower-tail estimate on the fresh proposal. It does not by itself prove that any request supplies the required marginal grid, or bound the admission probability at L3.
