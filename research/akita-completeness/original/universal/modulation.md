# A single big sign with arbitrary linear modulation

Fix one raw X₂ row and one T₂ band in [innovate.md](innovate.md). Choose one interior T₁ product. Hold T, the other eight T₁ products and just the **eight setup slots** of the band used for this product. If the product is still free on one big sign, hold the opposite sign as well. The target reading admits uniform comparison on these leaves retaining these observations except for mean variation below **2⁻²³⁰** per fixed choice. This does not price the rank test. It uses the [onefresh.md](onefresh.md) observation order, with one sign of freedom sufficient. Run [modulation.py](modulation.py) with [modulation.cpp](modulation.cpp).

Fix a nontrivial ordinary output character. Conditional on a value of the chosen product, the contributions from the peers have fixed multipliers. Their character average is identically zero or a constant times a linear modulation in the free sign, by the uniform affine fiber. The two halves of this product are related by y=±ιx+t for each free scalar x, where ι²=−1. Their digit phases use coefficients from separate setup slots. The offsets t and all modulations can depend arbitrarily on the leaf.

## Removing both the offset and modulation

Let F,G be the normalized scalar Fourier transforms of the two word phases of the eight radix-16 digits, as in [twohalf.md](twohalf.md). For an arbitrary scalar modulation the absolute word average is at most

    Σₐ |F(a)G(h+ιa)|

for some h, with the other choice of ι allowed. Put C_F(v)=Σₐ |F(a)F(a+v)|². Square the displayed bound, group pairs by their difference v and apply Cauchy in a on each difference. The result is at most

    Σᵥ √(C_F(v) C_G(ιv)).

These autocorrelations are even. This bound is uniform over **both** nuisance parameters.

Let c(v)=E C_F(v) for a uniform digit coefficient vector. On the original key marginal each word has this law. For one active ordinary sign the word coefficients are paired at distance 64 with multiplier ±ι as in onefresh.md. In each paired expectation,

    E[C_F(v) C_F′(w)] = c(v)c(w).

In fact each of the eight coefficient frequencies has absolute value ≤30 in an autocorrelation. Since 2·30²<q the two frequencies must vanish separately when their combination with ±ι vanishes. The two halves x,y use independent coefficient arrays. Thus expand the product of the square bounds and apply Cauchy between the x and y arrays, using independence across distinct word pairs. On dropping the indicators and averaging over the unrestricted slots we obtain an upper bound

    (Σᵥ √(c(v)c(ιv)))¹⁰²⁴

on the mean squared absolute conditional coefficient. This argument uses no independence after observing T.

## Computing the overlap

Replace F by F₀ using all 2³² digit strings in the scalar sum, retaining normalization 1/q. For every coefficient vector ∥F∥₂=1 and ∥F−F₀∥₂≤u=1/6500 by Parseval. Indeed the 99 extra strings have distinct residues. Let c₀(v)=E C_{F₀}(v). The vector √c has Euclidean norm one. Its distance from √c₀ is at most (2+u)u, by taking the norm of the tensor difference F⊗F−F₀⊗F₀ grouped by differences v, with the original coefficient probability included. Thus the overlap differs from the grid version by at most (1+(1+u)²)(2+u)u.

Write η=2³²/q. Expanding the full digit strings gives

    R(z) = (256 + 2 Σ_{j=1}^{15} (16−j)² cos(2πjz)) / 16⁴,
    c₀(v) = q η⁴ ∏_{j=0}^7 R(16ʲv/q).

Indeed the squared modulus of the transform factors into squared single-digit Fourier averages. In each coordinate integrating a product of two such squared moduli pairs equal digit differences, giving R.

The checker bounds √R on each interval of length 16⁻⁴. At its two ends use the cosine Taylor upper polynomial through degree 20 at angles reduced to [0,π] and rounded down using the checked lower bound on π from Machin's formula. Alternation after this degree and monotonicity of cosine justify this. Add a second-derivative interpolation allowance using 2π<7, then take upward square roots. For each four-digit block x, bound the product of the four consecutive factors √R by L(x) in units of 2⁻³⁰. Maximize any digits beyond this block for that factor. This is the same splitting as [axis.md](axis.md) with a different table.

At v and ιv take the first two consecutive blocks each, giving four table values. Since q<2³², the grid overlap is at most η⁴ times the sum of their integer products divided by 2⁸⁸. The integer loop checks this ratio below .0444. The four entries are ≤2²¹ each, so the sum fits below 2¹¹⁶. The explicit multiplier 983270775 has square −1 modulo q and the other square root gives the same overlap. With the perturbation restored, the 1024th power is below 2^(-4096−460). Apply Parseval on the 128 output coordinates and Cauchy over leaves to obtain the stated price.
