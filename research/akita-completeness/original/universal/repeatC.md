# Repeated blocks need neither C rank test nor a first D₂ test

Use the repeated-input law, order and notation of [repeatall.md](repeatall.md), [repeatH.md](repeatH.md), [triangular.md](triangular.md) and [fourlate.md](fourlate.md). This note drops the C₀ and C₁ rank tests and prices the first D₂ projection and the second D₂ through C₀. It also supplies the second B₂ exterior correction test. The simultaneous rank with the six interior response rows of X₃ remains a separate requirement, as do the earlier setup directions and exterior reserve. For this joint test use the image of C₀ **on the high interval itself**, times seven full outputs. Equivalently only the six additional response outputs need be tested once the priced earlier implications hold. The new joint costs below are less than **2⁻¹⁶⁰**. Run [repeatC.py](repeatC.py).

Write I=[272,512), shortened to [272,464) in the s=16 case. Setup positions are ordinary 128-word cells unless marked big. Denote by c the deficiency of the formal C₀ product on I from its 255-dimensional codomain. The strategy permits c up to nine. When lifting earlier cells through C₀, charge up to c scalar restrictions before correcting the remaining image on I. These restrictions are determined by the C₀ multipliers alone. The second D₂ test through C₀ is also on I.

## Root binary bits through the eleven phase inputs

The common reduced B₀ is uniform at fixed common native product t and prefix sums V, except on joint mass below 2⁻¹⁵⁰⁰⁰. Here V comprises the eleven sums by residue modulo eleven on big positions [0,256). Indeed the B₀ multiplier repeats every eleven big slots and is the common digit packet d of [repeated.md](repeated.md). Vary the eleven sums on [0,1408) by varying one slot per residue beyond the prefix. Impose t by one big equation. For a nonzero reduced B₀ functional on s degree-128 signs, the setup dual ranks on d after restriction are at least 10·1024s by the paired big-sign argument of [twinB.md](twinB.md). This test uses only the fixed native equation. Enlarge the digit list to the ten independent nontop and one top digit at total cost below 2⁶⁶⁰ as in repeated.md. Use just two bits per scalar pivot even for top digits, giving surplus 2·10·1024s−128·32s−660>15000. This argument precedes the root high and compression observations.

The two X₂ rows 24 and 28 use a union of just ten of the eleven Y phases. At fixed t these ten are jointly uniform off the exception in [phase10.md](phase10.md). Thus after first integrating the common B₀ reduction one may retain it independently of those ten phases, at additional cost of their digit-grid density below two. This comparison is used only to price the second D₂ rank. For the first D₂ rank use the two late B₁ reductions of twinB.md instead, integrated on the actual earlier leaves before discarding other observations and applying phase10.md. The two comparisons need not be simultaneous.

## Two openings on a periodic grid

On the reference grid adjoin the unused phase as an independent dummy. With k=128a+h, 0≤h<128, the T₁ phase of row r at column k is

    4+8(r−16)+a+1{h≥64} modulo eleven,

and its letter index is (h+64) modulo 128. Fix a logical extension-field lane as in [opening.md](../terminal/opening.md). For each h shift the indices of the eleven independent phase letters by 1{h≥64}. This is just a permutation, leaving independent letters over all h and phases. First evaluate the seven low axes on these 128 letters, separately for each phase. The remaining three axes act by cyclic convolution on the eleven resulting values. This convolution is invertible since each factor (1−p)+pY^(2ⁱ) equals one at one and cannot vanish on a nontrivial eleventh root over the point field E of size Q=q⁴. The two wanted rows are distinct entries of the output. They have their actual digit law since the dummy was unused in them.

At a fixed point use the squared-characteristic recursion of terminal/opening.md with a full radix-16 grid, whose one-lane factor has mean ≤2⁻¹⁶. Exclude two Boolean coordinates among the low seven, costing at most 84/Q². Conditional on zero or one such endpoint use the full surviving face of 128 or 64 letters. In either case the expected single-lane chi-square divergence is below 2⁻¹⁸⁹, by the recursion in the checker. Discard divergence above 2⁻¹⁰. The total point loss is below 2⁻¹⁷⁸. On the rest all 11·32 lane inputs to the convolution are independent at the fixed endpoint. Their joint likelihood against independent extension fields has second moment at most (1+2⁻¹⁰)³⁵²<2. Invertible convolution and physical packing preserve this comparison, and projection to the two rows cannot increase that moment.

## Both D₂ comparisons

On the second D₂ use the eight ordinary positions [432,440) for row 24. Restrict setup changes to one degree-64 sign on these positions. Each polynomial is divisible by the other sign's degree-64 factor. Therefore the image of the formal C₀ map here has dimension at most 255−64=191, since its outputs are divisible by that same factor. On the uniform opening reference a nonzero target functional on the selected sign imposes at least 8·64−191 scalar equations on the sign projection of the digit cells. They are uncompressed digit pairs x±ιy, giving eight bits per pivot by short injectivity. The surplus is 520 bits after counting q⁶⁴ functionals. The other sign is unaffected. The C₀ coefficients are held by the first comparison above.

For the first D₂ use [192,200) and [224,232), the sixteen cells supplied by rows 24,28. They lie in [168,256). Require C₁ and the c C₀ obstructions to be preserved. To avoid any dependence of the test on the unknown earlier binary values, pay the following lists. Eight of the C₁ multipliers here use the late B₁ reductions integrated independently in the second comparison. The remaining eight are arbitrary binary cells, costing 1024 bits. The C₀ obstructions must also be held fixed. To this end retain the common root B₀ alongside the two phase openings. This is valid in the second comparison too: twinB.md retains that reading, then integrate it by the preceding conditional B₀ result at t,V before applying phase10.md. The earlier arbitrary binary cells need no further observation. For s active signs the surplus is

    (8/s)(16·64s−255−9)−1024−32·64s > 1900.

Here the same sign-pair argument applies for s=1, and for both signs use ordinary four-bit digit pivots. In both D₂ tests extend the uniform opening words to complete signed digit grids at the usual density below 1.001. By Cauchy with the second moment above the rank costs remain negligible after including the point, grid and earlier exceptional terms.

## Allowing the C₀ deficiency

On I there are at least 24 independent binary C₀ multiplier cells on the common root reduction grid: the repeated B₀ slices give two independent cells in each of twelve full bit planes. In C₁ the late B₁ reductions supply 44 such cells on [168,256), and 96 on [64,256). For formal multiplication with degree-127 forms the codimension is the degree of their greatest common homogeneous divisor, by the argument of [extension.md](extension.md). For n independent binary inputs the probability of deficiency at least k is at most

    2⁻²⁵⁶ + binom(127,k)·2^(−k(n−2)).

Use two seeds and select a divisor from the first nonzero one, including infinity and multiplicities. This prices c≥10 at below 2⁻¹⁷² before density, c≥4 below 2⁻⁶⁴, and the two C₁ conditions at thresholds five and two below 2⁻¹⁸² and 2⁻¹⁷⁵, respectively.

On [168,256) impose the c additional scalar equations along with C₁ in the first D₂, interior row-11 and s=18 low tests. On [88,136) charge them also for s=17. Each rank surplus in repeatall.md still exceeds 2500. When clearing C₁ changes on [64,168), impose up to 4+c scalar restrictions to lift through C₁ and C₀ together using [168,256). Indeed choose a section for C₁ first and then impose that the combined C₀ change be in the image on I. The first D₂ and other intermediate outputs can be corrected on the kernel of these maps by the just-described projections. Thus the obstruction space for D₃ is still determined before the T₂ and binary comparisons, now of dimension at most thirteen.

The D₃ list of fourlate.md increases to at most 7q¹³·32¹²⁸. In the non-Boolean case its uniform mass remains below 2⁻³⁰⁰⁰. For one Boolean coordinate let H be the single-lane collision probability on the 16-cell face used there. Use the sharper consequence of its same proof

    H≥2⁻⁶⁴,     E(H−2⁻⁶⁴) ≤ 4/(Q−2).

The first term is exactly the equal-input collision contribution. Apply Markov to the nonnegative difference with threshold 2⁻⁵⁰−2⁻⁶⁴. Otherwise the full collision probability is at most 2⁻¹⁶⁰⁰, giving conditional list probability below 2⁻²⁷⁰ by Cauchy. The weighted one-Boolean and multiple-Boolean costs together are below 2⁻¹⁹⁰. The remaining endpoint cost is unchanged.

## Earlier first reductions

On lifting [32,64) through [64,256) the prior H pair now has at most 1+c further scalar constraints, using the same order. Replace the stopping recursion of [pairedh.md](pairedh.md) by the checker here. For c≤3 the residual budget after the three H cells is at most 168. For 4≤c≤9 it is at most 174. The respective certified stopping thresholds are 176 and 122. In the second case multiply the final conditional bound by the earlier price for c≥4. This multiplication holds because the fresh binary grids are used on the actual earlier observations retaining C₀. It does not require independence between the H and C tests. The two-miss charge and the separate three-cell exception are unchanged.

This argument covers the preliminary V₂ correction as well: use the two actual lists, augmented by two independent dummy lists if desired, and restore both C branches, both D₂ equations and the exterior B₂ afterwards. Use it again for the two later tests of repeatH.md. In the s=16 addition charge at most 1032 scalar conditions instead of 1023. All these losses fit the stated allowance.

For the second B₂, on [4480,4800) the root correction first restores the eleven sums by opposite changes in big slots [640,1408), then imposes at most 4095 scalar equations for the native and high products, well within the allowance of 15000 in fourlate.md. This leaves the other requirements on the actual reserve and the response tests unchanged.
