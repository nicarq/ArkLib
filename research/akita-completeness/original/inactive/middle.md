# Root A quotient in the two-row branch

Use pairgap.md, N=2, a=0. Fix the input, ordinary query and passing root masks before setup. All bounds are on the fresh law of Stock.Challenge, with no conditioning on the later filters. Run python3 -B middle.py.

## Exact distribution

Write Y=X³², H=Y⁶⁴+1 and M,N for the two masks in Fq[Y]. They are units modulo H by pairgap. In one stride-32 lane let T,S be the two T₀ readings, reduced to degree <64. Then T is uniform, S=−MT/N modulo H, and the 32 pairs of lanes are independent. The A₀ reading of Stock.aQuotient in this lane is the ordinary polynomial (MT+NS)/H, since the root response vanishes.

Let g=gcd(M,N), m=M/g, n=N/g, d=max(deg m,deg n). Then this quotient is exactly distributed as

    g V,   V uniform on polynomials of degree < d.

In fact H is coprime to g, so the displayed space contains the image. The kernel consists of pairs (nU,−mU) with deg U<64−d by coprimality. Every such pair satisfies the original congruence, so the image dimension is d. This proves the joint law including d=0. In particular each coefficient of gV is either zero or uniform. This conclusion does not assume a uniform vector of all the coefficients.

If the fixed ratio admits a reduced representative a/b of degree e=max(deg a,deg b)<32 with b a unit mod H, then every compatible M/N satisfies Mb−Na=H J, deg J<e. Either J=0 and the reduced pair has degree e, or g divides the nonzero J and deg g<e. This also proves uniqueness of any degree <32 reduced representative up to a scalar, by cross multiplication.

For a concrete large family take native rows in blocks 1013 and 1014 with just the first native slot nonzero, respectively −X³² and 1, realizable as centered radix-128 digits. The cancellation condition is N=YM mod H. Choose a legal M with its 31 ones among the first 63 positions and the ten twos among the first 31 complementary positions, and any signs. Its last position is zero. Then N=YM as ordinary polynomials, with twos among the first 32 complementary positions. Both ranks fit below 2⁸⁷ since C(64,31)C(32,10)<2⁸⁷. The independent fresh root proposal mass is

    2⁻¹²⁸ C(63,31) C(31,10) / 2⁸⁷ > .262 · 2⁻¹²⁸.

Fix the ordinary point with coordinate 0 equal to one and all others zero. Each active native word has h=0, so its first multilinear weight is zero. The response and opening vanish, and d=1. The 41 nonzero coefficient functionals in each lane use just one independent uniform scalar. Thus uniformity up to omitted zeros fails even far above the proposed .0001 relative allowance.

## Packed middle donor

At c=129,…,140 of X₁[109] only A₀ can contribute, since consistency vanishes, its length is 2816, and the first seven B₀ slices vanish. The start of A₀ is 129·2048+768 in this row. Take any of the sixteen 128-word cells of the prospective L1 response at c, denoted z. Set y to its middle radix-16 digit vector, x=Stock.pack(y), and W diagonal of period (1,2,2,2). For independent standard real Gaussian G of dimension 128 and negacyclic convolution C(x), the following upper bounds are in thousands.

    k                                4    6     8    10    12    14    16    20
    ‖ ‖C(x)ᵀ √W G‖² ‖ₖ            430  777  1213  1736  2340  3022  3778  5497

The Gaussian estimate for any fixed x is k! (224 ‖x‖²)ᵏ on the kth moment. Diagonalize C(x) C(x)ᵀ in real harmonic pairs for odd frequencies πl/128. Each pair uses the orthonormal sine and cosine with scale 1/8. The restriction of W to any pair is (224/128)I since the weighted exponential at twice this frequency sums to zero by period four and odd l. Thus each pair contributes a multiple of a chi-square of dimension two to the quadratic form. The sum of their means is the trace 224 ‖x‖². Triangle inequality proves the estimate even with dependence between pairs.

Packing gives ‖x‖²=‖√W y‖². As |zᵢ|≤124, the prescribed representative is zᵢ itself, and |yᵢ|≤1/2+|zᵢ|/16, including at 120 or above. Hence it suffices to bound the 2k norm of ‖√W z‖/√224.

Fix the later support and setup. Write √W z/√224 as a sum of 31 vectors vⱼ times independent fair signs. The 2k moment of the length is at most

    E(ε₁+⋯+ε₃₁)²ᵏ · (Σⱼ ‖vⱼ‖²/31)ᵏ.

Expand the kth power of the sum of signed inner products. Surviving terms have only even multiplicities, so Cauchy bounds them by the corresponding scalar terms with lengths as coefficients. At fixed sum of squares, averaging any two squared lengths increases the scalar moment. For two coefficients a,b, their signed sum has 2r moment equal to the mean of (a²+b²±2ab)ʳ, nondecreasing in |ab|. Expand against the other signs and use vanishing odd moments. Repeating averaging to equality gives the displayed bound.

Use Jensen over taps in this last average. At a fixed tap, the 128 positions have four consecutive runs of 32 original stride lanes each, starting at 0 or 16 mod 32, with possible negacyclic signs. The A₀ plane alignment is a multiple of 32. Jensen over these runs reduces the kth moment of ‖vⱼ‖² to one run's weighted mean of squared digits, with eight weights 1 and 24 weights 2 divided by 56. Its 32 entries are independent by the lane law. Each is zero or a radix-eight digit of an individual uniform field word. On the centered 32-bit grid all ten lower digits are uniform on [−4,3] by bijection modulo 8¹⁰. The top digit has magnitude at most two by the carry formula, so its positive even moments are bounded by those of a uniform lower digit (already the second moment is 5.5). Extending each field word to that grid costs ρ=2³²/q on nonnegative tests. Thus a bound Bₖ on the kth moment of the average is ρ³² times the corresponding moment for independent uniform lower digits.

Writing Sₖ for the 2k moment of the sum of 31 signs, the table uses

    224² (k!)^(1/k) (1/2 + (Sₖ Bₖ)^(1/(2k))/16)².

The checker performs integer convolutions and upward rational roots. This bound is individual for each packed cell and allows dropping later passage indicators on the nonnegative moment. The same argument covers X₁[109] raw T₀ packets if each contiguous 32-word run of a plane is uniform before digit extraction, as follows from universal/marginal.md. The calculation does not bound the low digit by the middle one.
