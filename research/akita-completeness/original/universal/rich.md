# Four active packets suffice at low rank

Use [resample.md](resample.md) on any one of its eight rows, with the same prior and first-pass factor. A complete packet in a raw X₁ row means that all eleven big slots of a nonzero native row's reading occur in this raw row on the **full** response columns F. Take one such packet in each of four distinct raw rows. Write h for the sum of big sign ranks of these four native rows on the original setup and D for the scalar rank of the partial observations in resample.md.

The following upper bounds on D suffice for b joint bands in a list. The columns shown include every range for h≥5. There is no lift assumption. In particular any fixed pattern with four active packets as above and at most eleven native ranks on **each** sign among all touched rows has a band. A single nonzero block repeated arbitrarily often at selected packet positions needs no regular spacing in this argument. Activity of just the four indicated occurrences suffices for all ten bands in that example when every other block vanishes.

    h       b=1     2      3      4      5      6      7      8      9      10
    2       24491  21581  18671  16295  13967  11639   9311   6983   4655  2327
    3       40671  36143  31615  27087  22559  18111  14489  10867   7244  3622
    4       56921  50768  44615  38462  32309  26156  20003  14767   9844  4922
    ≥5      73151  65375  57599  49823  42047  34271  26495  18719  12441  6220

Use these tests or resample.md with the common price below 2⁻¹⁶¹, deciding the method on each row by the input. See [rich.py](rich.py). Low ranks with sparse support remain a separate question.

## Counting the arrays without enumerating the functionals

Work over an algebraic closure of the prime field for counting only. Suppose an array lies in the image of a bilinear map on spaces of dimensions u,v≥1. If each scalar output belongs to a prescribed grid of size m then there are at most

    binom(u+v−2,u−1) m^(u+v−1)

possible output values of the whole array. Indeed the map factors through a linear map on the cone of rank-at-most-one u by v matrices. This cone is irreducible by its parametrization and the minor equations. Its degree-j homogeneous coordinate space has dimension binom(u+j−1,j)binom(v+j−1,j), since all monomials of bidegree (j,j) occur. Thus it has dimension u+v−1 and degree binom(u+v−2,u−1). To see the count, recursively slice an irreducible affine piece by a nonconstant linear output at the m permitted values. Each slice has dimension at most one less and sum of component degrees at most the old degree, by the hyperplane case of Bézout. Explicitly, on the projective closure multiplication by the hyperplane form is injective in the homogeneous coordinate ring. The Hilbert polynomial of the quotient is the first difference. All components of a nonempty proper hyperplane section have codimension one by the principal ideal theorem, so their degrees sum to at most the leading-coefficient degree of this quotient, discarding multiplicities and components at infinity. When all outputs are constant there is at most one array. This proves the bound by induction, without assuming finite fibers.

On the selected band let a be as in resample.md. If a=0 there is no nonzero failure. For both small signs the possible unpacked arrays are obtained by applying the two inverse field multipliers of the dual to a vector of L, followed by fixed linear transformations. This is bilinear in at most a and 128 parameters. Use m=16. On one small sign use the unpacked *sign projection* as output. This takes at most ⌊a/2⌋ and 64 parameters, with m=256 per scalar, and determines the logical digits by shortness. In each case the dual is identified by trace pairing, so inversion here just parametrizes the field multiplier after the fixed conversion between the pairing and coordinate functionals. Omitting zero-dimensional cases, sum all three counts and take K to be the bit length. This smaller K also works in resample.md.

## Excluding concentrated failure on the masks

Fix all masks except a set J of s contributing rows, and prescribe a set of four different indices in J. Let H be as in resample.md, and Hⱼ the analogous individual atom exponent of each prescribed raw row. It suffices that

    H ≥ (s+1)(K+171)+170,     Hⱼ ≥ 2K+450 for those four j.

At a setup with probability p≥2⁻¹⁷⁰ of the bad passing event over J, first suppose no affine hyperplane over the chosen big sign contains event mass ≥2⁻¹⁷¹. Draw s+1 independent witnesses on J, keeping the outside masks fixed. With probability ≥2^(-(s+1)171) they are bad passing and affinely independent, since each proper affine span is contained in a hyperplane. The proof in resample.md now recovers all s raw rows on F by subtraction, without a free row. Its bound on the mass of such setups is 2⁻¹⁷⁰.

Otherwise a heavy hyperplane exists. It can involve at most three mask variables. To see this, project the expanded masks to the big sign field. For its uniform mask distribution μ the probability that two independent sums of two masks agree is <2⁻¹⁷⁵. Equality in projection implies equality as short integer polynomials. Enlarge the support list to every 31-subset of the 128 positions for counting only. If the sum has d doubled signs, s₀ canceled pairs and j=2(31−d−s₀) single signs, the number of possible sums is binom(128,d)2^d binom(128−d,j)2^j. Each has at most binom(j,j/2)binom(128−d−j,s₀)2^s₀ ordered representations. The checker sums the squares of these counts with the indicated multiplicities and divides by 2^(4·129). By Fourier inversion on the additive field group and Hölder, the same upper bound applies to a prescribed linear combination of any four independent masks with nonzero coefficients. Indeed each coefficient permutes the Fourier characters and the fourth-power average is the equality probability just counted. Fixing further masks proves the support assertion.

Pick a prescribed j outside that hyperplane's support. At this setup, random masks on the other variables fall in the hyperplane with probability ≤2⁻¹²⁹ by one pivot. Hence with probability ≥2⁻¹⁷² over those masks the remaining bad passing probability at j is at least 2⁻⁴⁴. Otherwise the total event mass on the hyperplane is at most 2⁻¹⁷²+2⁻¹⁷³. Draw two masks at j, both bad passing and distinct, which costs probability at most a factor 2⁹⁰ on this favorable set. In reverse order the two arrays have at most 2^(2K) choices and the difference recovers the raw row j on all of F. Thus this branch costs ≤2^(172+90+2K−Hⱼ) per j, even though the hyperplane can depend on setup. Sum over the four j. Including low p and the full-span branch, the total is below 6·2⁻¹⁷⁰ per band, fitting the stated price.

For the table use s=4, H=32767h and Hⱼ=65535, since all complete packets are determined by the raw arrays and each active packet is individually uniform. The arithmetic uses the enlarged rank upper bound in resample.md. Multiple choices of packets or methods require only one fixed choice before setup.
