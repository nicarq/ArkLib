# Low donor with arbitrary common factors

Under middle.md, let Q=‖C(x)ᵀ √W G‖² for x the packed L1 low digits at any one of the 16 cells of X₁[109,c]. These upper bounds on ‖Q‖ₖ are in thousands on the unnormalized fresh law. They use no rank hypothesis. They include the displayed colex enlargement once. Use python3 -B mac.py and python3 -B ray.py with assertions.

    c                    k=4    5    6    7    8
    129                 3867 4926 6050 7217 8409
    130…138             3329 4237 5246 6333 7470
    139                 3882 4851 5859 6902 7973
    140                 4105 5227 6431 7615 8846
    130…138, n≥41       3077 3873 4784 5795 6877

The extra line uses n defined below, for example whenever one reduced mask is a monomial of degree zero or d. If d=0 the entire quotient vanishes.

## Reduction to one 16-word stretch

Let A be the support of the coefficient functionals of gV in one lane, with V of length d>0 as in middle.md. Equivalently A=supp(g)+[0,d) in integer indices, with no cancellation since V has separate indeterminates. Thus A has indices 0 to 62 at most, and supp(M)⊆A∪(A+1) by M=gm. In particular |A|≥21 and |A∩[0,40)|≥9 since M has at least 17 entries below 40.

For c=130,…,139 set n=|A|. For c=129 use n=|A∩[0,40)| and for c=140 use n=|A∩[40,64)|. Ignore a case n=0 since Q vanishes. There are 2n potentially active 16-word stretches of X₁ at c. This follows by cutting the A₀ planes at word 1280 and using their offset 768 at the beginning. Every active stretch consists of sixteen independent digits of uniform field words. Stretches in opposite parities of the stretch index use disjoint groups of 16 stride-32 lanes and hence are independent. Dependence inside a parity is unrestricted.

The Gaussian comparison of middle.md gives E Qᵏ≤k!·224ᵏ E ‖x‖²ᵏ. Write the packed energy divided by 224 as the average of eight quantities R, one per 16-word stretch of the response, each a weighted mean of the squared low digits with weights (1,2,2,2) repeated four times and divisor 28. Apply Jensen to Rᵏ. It suffices to bound one stretch with Gaussian factor k!·224²ᵏ.

Enlarge the nonnegative moment to all supports of weight 31 on sites 0,…,126. Indeed the colex cutoff 2⁹⁸ lies below C(127,31). Retain the price C(127,31)/2⁹⁸. For the fixed response stretch each tap sees a distinct input stretch, up to overall sign. The one omitted tap removes at most one active stretch. Label the two independent parity groups so their active counts are n and m with m=n or n−1.

## Signed elementary average

For a vector c of 127 real numbers in [−1,1], let e be the mean of the products over all 31-subsets and h its ordinary arithmetic mean. Then

    e ≤ (max(h,0))³¹ + 10⁻⁵.

Here is a finite proof checked by mac.py. Maximize e at fixed h, taking a maximizer with fewest interior entries. Any two distinct interior entries, varied at fixed sum, give a function affine in their product by symmetry and multiaffinity. Unless constant it has nonzero derivative there. If constant a boundary can be reached, contradicting minimality. Hence b interior entries are all equal to 1−2p, and i of the endpoints are negative. In degree b Bernstein form the coefficients of e are K(i+j)/C(127,31), 0≤j≤b, by independently replacing the b entries with signs of mean 1−2p. Here K(r) is the coefficient of z³¹ in (1−z)ʳ(1+z)¹²⁷⁻ʳ. The checker elevates to degree max(b,31), using h=(127−2i−2bp)/127. On each interval it certifies one of 10⁻⁵−e and 10⁻⁵+h³¹−e nonnegative by its Bernstein coefficients. Midpoint subdivisions use repeated pairwise sums with common powers of two cleared. Either comparison suffices regardless of the sign of h. Applying to −c gives the reverse signed estimate as well.

## Averaging two representative taps

On (ℤ/16)¹⁶ let F=Rᵏ using centered residues. Its normalized Fourier coefficients have sign σ(t)=(−1)^(Σ tⱼ) or are zero. Indeed shifting every coordinate by eight gives nonnegative coefficients by universal/dyadic.md, and their sum is 64ᵏ.

At fixed inputs the response characteristic at t on the enlarged shell is e for the 127 numbers cos(2π〈t,Uⱼ〉/16) of the input stretches Uⱼ, inactive stretches giving one. Use the signed estimate at σ(t)c. By convexity of the positive part raised to 31, replace the mean h by an average over a single active representative in each parity, selected uniformly and independently. Specifically the upper bound on σ(t)e is 10⁻⁵ plus the average of (max(σ(t)H,0))³¹ with

    H=1−(n+m)/127 + (n/127)cos(2π〈t,U〉/16) + (m/127)cos(2π〈t,V〉/16).

When m=0 omit that representative. The selections can be the same for the entire frequency sum. For |s|≤1, (max(s,0))³¹ ≤ s³⁰(1+s)²/4 by (1−s)²≥0 on the positive half. Consequently the bound on E F is

    10⁻⁵·64ᵏ + E [ F(Y₃₀+8)/4 + F(Y₃₁)/2 + F(Y₃₂+8)/4 ].

Here 8 means translation of every coordinate. For the calculation only, Yⱼ is the sum of j independent steps conditional on U,V. A step is ±U with total probability n/127, ±V with total probability m/127, and zero otherwise, with fair signs. This formula follows by Fourier inversion since H is the step characteristic, the even powers use absolute coefficients, and the odd power restores their signs. The real mask still has 31 distinct taps.

The representatives are independent vectors with iid entries by their opposite parities. Charge ρ³² on the nonnegative bracket to use the centered 32-bit grid for both. For the top digit use floor((v+4(8¹⁰−1)/7)/8¹⁰) by iterating Stock.digit. The lower digits are individually uniform. The checker iterates the two net signed step counts modulo sixteen, then convolves the 16 scalar moment lists at fixed counts. It maximizes over representative types including both orders at c=139.

For the top-only tail also use |low(z)|≤|z| and the sign equalization in middle.md on the 16-word stretch. At j active taps the sign moment is 2⁻ʲ Σᵣ C(j,r)(2r−j)²ᵏ. Jensen over the active taps leaves the kth moment of one 16-entry weighted average of top squares, at cost ρ¹⁶. Use the hypergeometric count for 2n eligible sites among 127, increasing to this count if necessary since adding one independent sign increases every even moment. The zero-tap case contributes zero. Take the better estimate separately at each n before maximizing. All reported roots are checked by integer powers.
