# Two estimates of a word's energy

This is the numerical part of [the removal of V₃](latefree.md). It supplies both upper-tail comparisons used on the principal branch after the character bound in [projective](projective.md). It uses no further assumption about the input. Run [listgrid.py](listgrid.py) with [wave.json](wave.json), [listbins.cpp](listbins.cpp) and [listprice.py](listprice.py) as indicated there.

Use a centered integer representative y modulo p=2³²−99. Put t=y/p, and let D(y) be the sum of the first five balanced radix-64 digit squares. The last digit square is bounded by four. We construct two upper bounds g for D, with A a bound on the absolute Fourier sum of f=g−ν on the prime field, W a bound on its largest coefficient magnitude, and constant coefficient at most W/8 in magnitude.

| Bound | A | W | ν | Degree of the polynomial square |
|---|---:|---:|---:|---:|
| Middle | 13000 | 760 | 1717.9375 | 22 |
| Upper | 4090 | 235 | 1848.5 | 34 |

## The middle comparison

Use w equal to the indicator of [−1/2,1/2] convolved on the line with uniform density on [−1/64,1/64]. Define

    g(y) = Σ_{l∈ℤ} w(t+l) D(y+lp) + 670 max(0,1−64 dist(t,1/2+ℤ)).

The five low digits are periodic modulo 2³⁰. Shifting by p or −p acts like shifting by −99 or 99. The first square changes by at most 1024. The radix quotient changes by at most two, and each of the next three by at most one. Neighboring digit squares differ by at most 63 even at wrap. Thus the change in D is at most 1024+5·63<1340. The tent compensates for the resulting change, since the weight of the other lift equals half the tent normalized to height one.

Use the period coefficients in [bias](bias.md), now with a smooth change of period as in [finish4](finish4.md). A frequency θ on the integers is multiplied upon periodization by sinc(i−pθ) sinc((i−pθ)/32) at index i, with sinc(x)=sin(πx)/(πx). These coefficients are absolutely summable, and collecting aliases modulo p only decreases the bound. With s=pθ−round(pθ), their absolute sum is ≤1+3|sin(πs)|. Indeed charge the nearest term by one. For indices at distances j±s, 1≤j≤10, use the paired reciprocal bound of bias.md. The tail uses 32/(π²(j−1/2)²). The total multiplier of |sin(πs)| is at most

    (2 H₁₀ + 1 + 64/(π·9.5))/π < 3.

Thus listgrid.lower uses the calculation in bias.md with 15 replaced by 3 and the worst multiplier 16 replaced by 4. The contribution of the tent is at most 670 by its nonnegative Fourier coefficients after centering at its peak. Ignoring all constant terms in this calculation and allowing .2 for the final constant gives the indicated A. The histogram calculation below bounds the centered L² norm by 760. Cauchy gives W.

## The upper comparison

Write r for the first balanced digit. For j=1,…,4 put n=64ʲ, kⱼ=2³²/(64n) and

    b₁=9/20,    bⱼ=99/(2n)+32(n−1)/(63n)  for j>1,
    hⱼ=(64 dist(kⱼt,ℤ)+bⱼ)².

For j>1 this bounds the true square as in finish4. Indeed the quotient after j digits is (y−Δ)/n where |Δ|≤32(n−1)/63, and the square root of the digit square is the distance of that quotient to 64ℤ. For j=1 use |r+99t|/64 instead of b₁ in the digit bound. Consequently the excess over h₁ is at most (v−b₁)₊(64+v+b₁) where v=|r+99t|/64. At r=−32 enlarge v to (32+99|t|)/64. This makes the target symmetric under y↦−y.

Use the integer triples (a,b,z) listed in wave.json, G=2²⁰ and

    J(r,t) = 6699/16 + Σ (z/G) cos(2π(ar/64+(b−29a/64)t)),
    g(y) = J(r,t) + Σⱼ hⱼ.

The list is a choice of coefficients. Its optimization is irrelevant to the proof. The following finite checks prove that J dominates r² plus the excess just obtained. It suffices to check 0≤t≤1/2 for all 64 residues, by symmetry. On the mesh of step 1/M with M=2048, listgrid.table verifies the desired lower bound with margin 1/200. The right side is convex in t. The linear interpolation error of J is at most

    π²/(2M²) Σ |z/G| (b−29a/64)² < 1/200,

by the second derivative bound. This proves the pointwise inequality throughout the interval.

The mesh computations use the real parts of the powers of a unit circle step of angle 2π/(64M). To check them with integers, use the alternating series for Machin's identity π=16 arctan(1/5)−4 arctan(1/239). Round the fourth and third order trigonometric polynomials at this angle to a grid of S=2⁶⁰. Each component error is less than 2/S by the checked remainder. Round both components down after every multiplication. The Euclidean error after k≤64M steps is at most 8k/S by induction, using the triangle inequality and that the approximate factor has norm at most 1+3/S. In the sum of cosines the resulting error is below 1/G. The printed table uses one final downward division by G in the sense of keeping the integer part of G times the value. Hence (table−1)/G gives a lower bound on J and the total absolute error is below 2/G.

Because p≡29 mod 64, the nonconstant frequencies of J are ±(a⌊p/64⌋+b). The script checks they are distinct and nonzero. For hⱼ the centered absolute sum is at most 2048/3+32bⱼ and the coefficient at undilated index n≠0 has magnitude at most 225/n², as in finish4. The modes through absolute index 31 across the four hⱼ are disjoint. The script checks their overlap with J explicitly. For a particular prime frequency in each dilation at most one index has magnitude ≤(p−1)/2. The absolute sum at larger indices is ≤4·225/(p−1) per dilation. This proves W. Adding the four centered sums, Σ|z/G|, and .2 for the final constant proves A.

## Checking the independent expectation

The C++ histogram covers each field word exactly once. For the middle comparison use both signs at y>0, since D need not be symmetric. Unsigned wrap in digits preserves the low 30 bits needed by that calculation. With a=max(0,64|y|−31p), the added term is a(D(other lift)−D(y)+1340)/(2p). For the upper comparison use evenness, the mesh table with linear interpolation, and the four bⱼ and distances rounded down on the grid G. All reductions precede the 26-bit shift. The table numerator is below 1600Gp, the squared sums below 6000G². Both fit unsigned 64-bit arithmetic. The output bin B is the integer part after scaling by 16. In each case

    |g−B/16| ≤ 1/16 + 1/200 + (4+4·68·2)/G < .07.

The error includes the cosines, interpolation, downward division and the two roundings before each square. Compute ν by rounding the mean of B to the nearest integer and dividing by 16. The script checks |E(g−ν)|<.2 and the histogram second moment about ν below 759². In particular ‖g−ν‖₂<760.

Set Z=Σw(g−ν)/28000. For the independent comparison only let Z₀ use B/16 in place of g. In the L² norm, replacing P(Z) by the expansion about Z₀ costs at most

    Σⱼ (.07·896/28000)ʲ ‖P^(j)(Z₀)/j!‖₂.

The moments of Z₀ use exact binomial convolution on 128 single and 384 double weights. The independent term in projective.md uses the square of this sum. The Fourier errors always use g itself. As in finish5 the polynomial P is chosen by powers5.fit and checked directly by exact coefficients. Positivity of its expansion about the indicated lower endpoint makes it positive and increasing throughout the tail. Since U₅≤896(ν+4)+28000Z, divide the resulting moment bound by P((x−896(ν+4))/28000)². The middle estimate is used for x≥1780000. At x≥1900000 take the cheaper of the two.
