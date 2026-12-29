# Reducing the earlier L4 moment to two middle cells per position

This is an alternative to the eight-column grouping in donor4.md on the same comparison grid. It is conditional on the same data. Use the same two opening faces, cost 1.015 and endpoint exception <2⁻¹⁴⁷. The checked arithmetic here is in column4.py. In the notation of tilted4.md this concerns the remaining uncentered moment at T=97 or 108 times 10⁻⁹. It is not a bound for that entire moment.

## Individual columns

Let A be the free T₁ digits in the two reserved parts of each varying row in donor4.md. Let B be all the remaining free T₁ digits. For fixed B, the only Z₂ contributions depending on A have output index j≥240, by the face choice. At j<240 the only other varying terms are the m=14 or 11 opening rows of X₂. Use conditional Hölder over A at exponents 6/5 on all j≥240 and 6 on all j<240. In the latter term compare the m opening rows simultaneously with independent words as in donor4.md. The rows use independent A positions and the score is common. For each replaced j apply the same determinant inequality at 6T, then take the sixth root. Thus with τ=85/4, D=4·31², set

    c=1/(1−12TτD),    h=Tτ·12152(1+6TτD c).

Pay at most 1.015 exp(8m h)≤exp(3.34). Use y'ⱼ with these opening entries replaced by means, and cⱼ=c on the 8m positions, 1 otherwise.

Apply the variable-by-variable Hölder inequality of donor4.md to the first term over A, since each T₁ input now touches three raw output positions. The result is a product over j≥240 of

    (E_A exp((18/5)T ‖y'ⱼ‖²))^(5/18).

The other columns contribute exp(T cⱼ ‖y'ⱼ‖²). Each variable of B also occurs in at most three of these factors. Apply the same exponent-three inequality over B. For j≥240 use concavity of the 5/6 power to bring the B average inside the A integral. For j<240 enlarge 3Tcⱼ to u=(18/5)T by interpolation with zero (c<1.119). The resulting bound, including the above price, is

    exp(3.34) ∏ⱼ ( E exp(u ‖y'ⱼ‖²) )^(T cⱼ/u).

In each integral X₃ rows r<6 use six distinct raw L2 positions k=floor((512r+j)/3), exactly two on each plane, checked in column4.py. These positions are independent on the grid conditional on fixed earlier data and prospective masks. In particular neither of the two middle-plane vectors is needed to determine either of the two low or high vectors at this j.

## Two low vectors

Write Mᵣ=√w CᵣP using the signed L3 mask. Each low vector l of 128 residues is centered at −1/2 and subgaussian with proxy 22 times identity. To see this use just one full T₁ donor with L2 mask C'. The vector modulo 16 is uniform on a translated subgroup containing all even vectors, by invertibility of C' and the Smith factors of P. The same holds conditioning on other cells at this position. Given its parity its entries are independent, centered at −1 or 0, and have subgaussian proxy 21 from signs scaled by 1,2,4.

Over the binary field any vector in the kernel of Pᵀ is zero on singletons and constant on each pair. The two positions of a pair differ by 32, 64 or 96. Thus every kernel polynomial is divisible by 1+X³² in the ring modulo X¹²⁸+1. The same holds for the kernel of Pᵀ(C')ᵀ by invertibility of cyclic multiplication. Consequently no nonzero word supported in a single aligned 32-position interval is in this kernel. The parity bits within each such interval are independent fair bits. Their conditional means relative to −1/2 have subgaussian proxy 1/4 within the interval. Hölder over the four intervals gives proxy one for the full vector, hence 22 after adding 21. This proof uses no periodicity of the binary packing kernel.

Suppose each of the first six L3 masks has squared operator norm ≤L. Each Mᵣ has squared operator norm ≤4L and squared Frobenius norm 12152. Integrate the two independent low vectors in each term at tilt u by the determinant comparison in e4.md. With v=22u and D₀=8L set

    C=1/(1−2vD₀),    P₀=22·12152·2(1+vD₀ C).

Pay exp(uP₀) before the outside power. Substitute their logical means and raise the inside tilt to w=uC.

## Two high vectors

At one high position let Z be the integer L2 response, z its mean over the free T₁ cells and l,m its two balanced lower digits. The varying contribution at the current L3 output is

    Mᵣ ((Z−z)/256 + (−l−16m−8.5)/256 + (z+8.5)/256).

The middle numerator here is −l−16m−8.5, since −l−16m lies in [−119,136]. Write U for the first mapped term and R for the second. Incorporate the final deterministic term into the translation x. Put b²=4L·128(255/512)². Then ‖R‖²≤b². Let K bound the maximum, over odd roots, of the sum of squared magnitudes of all varying L2 masks in this position. Thus U is centered subgaussian with proxy Σ satisfying

    ‖Σ‖≤d=4L·2Kτ/256²,     tr Σ≤r=12152·2Kτ/256².

This uses the independent free digits, PPᵀ≤2I and the joint Fourier diagonalization of the varying C' matrices. Their set can depend on the position.

Apply ‖U+R‖²≤3‖U‖²+(3/2)‖R‖² and Cauchy to the two exponentials involving U and R in the expansion of exp(w‖x+U+R‖²). Put J=1/(1−12wd). The U factor costs at most exp(3wrJ+4w²dJ‖x‖²) by Gaussian comparison on exp(6w‖U‖²+4w xᵀU) and the square root. The R factor costs at most exp((3/2)wb²+2w xᵀE R+4w²b²‖x‖²) by the scalar bounded-interval subgaussian estimate on the projection. No independence of these terms was used. Thus

    E exp(w‖x+U+R‖²) ≤ exp(w(1.5b²+3rJ)) exp(wG‖x+E R/G‖²)
    G=1+4w(b²+dJ).

Use this twice, raising w to wG each time. The code checks 12wd<1 even at the deterministic L=961, K=14·961 bounds. The shift E R is deterministic given translations and masks. Each entry before applying Mᵣ can be computed from a one-coordinate cyclic convolution modulo 256. The remaining random terms in this local integral are two independent middle cells.

## Remaining comparison

The code prints the first opening cost excluding the 1.015 multiplier, its c, the upper total log spent on low and high vectors, and the ratio of final w to u. The third price uses the total outside coefficient ≤T(400+112c) and the preceding deterministic bounds. The smaller L and K values are examples of conditional prices only. Their restrictions are not established on the earlier law. The unsigned worst-case cost is far above budget. The middle-cell integrals, earlier fixed translations (including the other O₂ rows), and averages over masks and remaining inputs are still outstanding.
