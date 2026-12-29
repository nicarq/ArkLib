# Interior low donors averaged over the actual root proposals

Run `python3 -B aggregate.py` after the checks for [middle](middle.md), [ray](ray.md) and [rawlaw](rawlaw.md). The checker imports duo.py and linear.py. For one fixed native input and ordinary query in the N=2 branch of [pairgap](pairgap.md), restrict the fresh root law to a=0 and multiply its mass by 2¹²⁸. Also keep the [six bases](bases.md) event on the prospective L1 mask at row 109, priced once for the branch. For each fixed c=130,…,138 and cell i the bounds on the H norms, in thousands, are

    k          4    5    6    7    8
    upper   2740 3322 3974 4720 5575

These already pay the mask comparisons below. They apply before dividing by first-success probabilities. The bounds concern individual cells and do not imply independence.

## The fixed ratio

Both native blocks are fixed and at some common slot have unit entries, since a zero paired with a nonzero is impossible on cancellation. Thus the ratio of the two masks is fixed in the big ring. Since the map from Fq[Y]/(Y⁶⁴+1) sending Y to X³² is injective, the ratio in that ring is fixed too. If no masks realize it there is nothing to bound. Either mask specifies the other. On the scaled measure, an event on either mask alone therefore costs at most its probability for one ordinary root draw. Total scaled mass is at most one.

Use d,g,A,n as in middle.md and ray.md. For d>0 the set A is a union of intervals of length d. Each component has length at least d, so supp(M)⊆A∪(A+1) implies 41≤n+floor(n/d). Hence n≥28 when d≥2, and n≥40 when d≥32. When either reduced mask is a monomial, n≥41, as its support before reduction is a shift of supp(g).

## Large d

For d≥32 use the same 127-site comparison and signed inequality as ray.md. The first twenty active indices and last twenty are disjoint. Within each of these two lists the twenty field words in a given stride-32 lane are independent. This follows by triangularity from the first and last nonzero coefficients of g in the product gV. The assignment of a digit plane may vary by index, but all are lower planes.

At a fixed output stretch there are thus two lists of forty taps each, taking both parities. After omitting tap 127 trim each to 39. Within each list the 39 stretch vectors of sixteen uniform field words are jointly independent. For a Fourier frequency t with support size j≥1, use the signed elementary estimate and replace each of the 49 other signed cosines by one. By Jensen average the two lists so that one list is used twice. On its nonnegative contribution pay ρ⁶²⁴, rounded up to ρ⁶⁴⁰, to use independent lower letters.

The mean of each retained signed cosine is at most bⱼ=.642ʲ for j≥2. A nontrivial even frequency on one letter gives zero. Every odd frequency gives modulus ≤1/(8 sin(π/16)) by the geometric sum. For j=1 use b₁=.226 instead. The sign σ of ray.md is negative for an odd label. Labels ±1 have nonnegative real part before this sign, and the other odd labels have modulus at most 1/(8 sin(3π/16)). Negacyclic reversal does not affect the real part. By convexity on [−1,1] and independence, replace the 39 signed cosines by independent signs with mean bⱼ. Monotonicity allows the common upper mean. This leaves the bound

    αⱼ=Σₗ C(39,l) ((1+bⱼ)/2)^(39−l) ((1−bⱼ)/2)ˡ (max(0,127−4l)/127)³¹.

Use α₀=1. In prices(), D[j][k] is the sum of absolute Fourier coefficients with exactly j active sites for the kth power of the unnormalized weighted energy of 16 centered letters. For a single coordinate at power i the zero term is the average of x²ⁱ over [−8,7], the sum of other moduli is 64ⁱ minus that average by translation. Multiply by the weight to power i and convolve by powers and support count. Divide by 28ᵏ and include the 10⁻⁵ error on the entire absolute sum. Denote this kth moment upper bound after Gaussian and colex factors by H.

## Small d

All masks with d<32 reduce to the same coprime ratio by cross multiplication, hence a single fixed d and pair of polynomials up to common scalar. For d=0 the contribution is zero. For the following cases write B and L for the ray.md upper moments with n≥28 and n≥41 respectively. The checker uses the exact computed bounds before rounding.

Suppose a reduced mask after stripping powers of Y has degree h≥2. For the same mask before reduction, all legal draws must vanish modulo that polynomial. Conditional on the support and magnitudes, split indices into 32 disjoint consecutive pairs. At least nine contain two nonzero entries. Use eight such pairs. In the additive quotient modulo the stripped polynomial, the two signed directions in any pair are independent over Fq since Y is a unit and 1,Y are independent. By character orthogonality and Hölder over the eight pairs, any atom of their sum costs at most (C(8,4)/2⁸)². Indeed each pair's eighth absolute characteristic moment is the probability of zero for eight independent copies by symmetry, requiring four positive signs on each coordinate. Ignore remaining independent summands. Use B with this mass allowance.

For degree h=1 the same argument using forty individual signs gives C(40,20)/2⁴⁰ since all powers of Y act by nonzero scalars. If d≥2, at least one boundary coefficient of the mask is forced zero, either by a stripped Y factor or by degree less than d before stripping. The latter forces the top coefficient zero since deg(g)≤63−d. Charge also the probability of one forced zero. This uses B. If d=1 and the other reduced mask is monomial, use L without a forced zero charge.

If both reduced masks are monomials and d≥2, one is constant by coprimality. Its unreduced mask has at least the last two positions zero. Use L with the probability of these two zeros. For one or two specified zeros the checker uses the respective upper bounds

    C(64,31) C(33,10) / 2⁸⁷ times 23/64 or (23·22)/(64·63),

by enlarging to all disjoint supports.

If d=1 and neither reduced mask is monomial, normalize the relation as

    M=(1+tY)g,     N=(a+b tY)g.

The first and last nonzero positions force a,b in {±1,±2,±1/2} and a≠b. At the position following the first nonzero coefficient u of M, write m,n for the two entries. Then t=(n−am)/((b−a)u). This enumerates every possible triple in linear.py. If t or bt/a is ±1, one mask vanishes at ±1, impossible since it has 31 odd entries and absolute sum ≤51. Otherwise the checker counts alphabet pairs, even dropping the composition constraint. A transition with entries m,n consumes state x=(n−am)/(b−a)=t gᵢ₋₁ and outputs t(m−x)=t gᵢ. Starting and ending at zero after 64 positions gives fewer than 2⁸¹ possibilities for every fixed triple. No union over triples is required since the reduced ratio is fixed. Use the general ray.md bound with mass at most 2⁻⁴⁷.

In each of these cases if the small-d moment allowance is J with mass p, the combined bound is H+p(J−H) when J≥H. The alphabet count uses H+pJ.

## Two monomials at d=1

Here after swapping and choosing a sign N=±YM mod Y⁶⁴+1. The scalar must be ±1 by the two magnitudes. On the d=1 event M has last coefficient zero and g is a scalar multiple of M. Otherwise M has nonzero last coefficient, N differs from ±YM by a nonzero multiple of Y⁶⁴+1, and gcd(M,N)=1 by the unit property. Then d=63. Each slot c reads the last 768 words of one lower digit plane and the first 1280 of the next. Each plane uses a separate part of the same vector with the last 32 entries forced to zero. In every stride-16 lane positions 46,47 therefore vanish and all others are independent lower letters on the centered grid. Take 96 cyclically consecutive retained positions starting at 48. The argument of [rawlaw](rawlaw.md) applies with the very same sixteen mask starts. The tenth norm bound 1,675,595 is below 1,769,000 and extends to the lower orders by Hölder on mass at most one for fixed root masks.

For d=1, unless fewer than eight of the 31 ones of M lie in indices 40,…,62, there are at least eight also among indices 0,…,39. The scaled exception is at most

    Σ_{l<8} C(23,l) C(40,31−l) C(32,10) / 2⁸⁷.

Use L there. Otherwise in each parity, after omitting tap 127, pair seven of the ones from each side disjointly. Two stretches within each pair use adjacent lower planes of the same uniform scalar per lane, up to sign of the scalar. On the centered grid these two digits are independent uniform. Indeed the lower plane is determined by residues modulo 8ʲ for the higher plane index j. Conditional on these residues, the higher digit for either scalar sign is uniform by the fresh digit modulo 8ʲ⁺¹. This holds also for taking the negative as an integer even if it leaves the centered grid. On the original centered field range integer negation is exact.

In each parity keep exactly 30 of the ones with at least seven on each side. Replace the other signed cosines by one in the upper comparison on (max(σh,0))³¹. Jensen now uses one representative from each side of each parity, giving four stretch vectors. The comparison before the final polynomial majorization is the positive part raised to 31 of

    (67+σ(t) Σⱼ wⱼ cos(2π〈t,Uⱼ〉/16))/127,

where the two pairs of weights each sum to 30 and range between 7 and 23. For these four representatives there are 32 underlying field words since adjacent planes share scalars. The replacement by the centered grid must be on the positive part itself, before inversion, which is allowed since every frequency is weighted by its absolute coefficient. We pay ρ⁶⁴ for simplicity. On the grid the four vectors are iid. By convexity and symmetry the expected positive part power is maximized at weights (23,7,23,7). Apply s₊³¹≤s³⁰(1+s)²/4 as before.

Each step of the resulting comparison walk stays put with probability 67/127, or adds ±Uⱼ+8 with total probability wⱼ/127 and fair sign. The extra 8 accounts for the Fourier sign σ(t). Absolute Fourier coefficients require a final translation by 8. Given the four net signed counts modulo sixteen, the combined translation is eight if their sum is even and zero otherwise. This gives the moment J computed in duo.py. It uses lengths 30,31,32 with weights 1/4,1/2,1/4. For an individual coordinate, folded() counts the two signed walks from each residue at its absolute distance from zero modulo 16. combine() interleaves two such counts by binomial convolution, weighting the choices by their tap weights, and sorts the resulting two distances. A further convolution interleaves both pairs and a final binomial inserts the idle steps. Sorting all four distances is valid for prices() since the letters are iid. Conditional signs of net counts may be symmetrized independently by reflection of the walk, including at self-inverse residues. Only eight choices are needed by global negation. The one-coordinate letter counts are modulo sixteen convolutions, raised to sixteen independent coordinates by weighted moment convolution.

With p the probability allowance for one specified zero and e the eight-ones exception above, the final bound is

    (1−p) 1769000ᵏ + (p−e)J + eL.

The checker verifies the required ordering. This completes the root average for each fixed pair of active rows.
