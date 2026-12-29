# Local comparisons on M when the first 256 positions can be exposed

Use the [localouter.md](localouter.md) or [widelocal.md](widelocal.md) exterior B₀ correction. The two additional tests here are alternatives on the fixed input, ordinary query and returned root proposal. They do not require independence of any T₀ values from the first 256 positions P. Each gives exactly the second marginal of [lastpair.md](lastpair.md), keeping the **whole P**, X₂, the L2 selection, response, openings and all other readings on M=[208,224). Use this after substituting the binary readings in the relevant integrals. There is no comparison of the full complement at this step. The earlier exterior exception is unchanged.

* A short raw window gives the two products of row 18 at additional price below 2⁻⁵⁰⁰⁰.
* The opening test gives the two products of row 12. Its exceptional event **depends only on the fixed input and root proposal and the independent L1 point**, with conditional probability below 2⁻⁸¹. [Partial ranks](../terminal/rareM.md) price this event using affine density on two ranges and a deterministic bound on the largest losses. The raw point probability is too large to include directly in a 2⁻¹²⁸ failure budget. The test on the fixed input itself has no probability estimate here.

The checker is [localM.py](localM.py).

## Raw window

Choose t in 20,…,28 with nonzero fixed row F[t]. Among offsets j with floor((64·18+j−988)/8)=t select four offsets. At each band 8 and 9, on each pure ordinary sign, require the scalar obstruction of (T,D,A) on this four-offset window modulo the exterior beyond 639 to be ≤3200. Corrections may also use bands 4 through 7 if they keep the opening products at 4 and 5 fixed. For the unconditional numerical price use only bands 6 and 7 and the exterior as correction support, independent of P and the L1 point.

This hypothesis already follows from the literal T-only lift of widelocal.md on its union of windows when t is in {20,25,26,27,28}, because [0,4) and [39,64) contain four such positions in those cases. For rank-loss tests use the four-offset test itself, since separate ranks need not hold on their union. At t=20 or 28 the opening-15 or late window of widelocal.md already provides these four positions.

A failed projection through (T,D,A) forces the multiplier sign array on the chosen window into a scalar space of dimension ≤3200 for a fixed nonzero sign dual. There are no other M readings in that band. After undoing packing each determining coordinate takes at most 16² values and determines its two digits. The four slots give all digits of 1024 words of T₁[t]. These words are uniform on the original setup marginal, since a nonzero short multiplier is a unit. Thus the rank price is at most 4·2^(8·3200+2048)/q¹⁰²⁴. This uses no conditioning on the other native readings. Actual corrections preserve the earlier measurements including B₀, so the independent pair of products is obtained at fixed P.

## Opening test with arbitrary scalar obstructions

Let E be the L1 point field, of size Q=q⁴. Let U consist of increments on the two target bands 4,5 and allowed correction bands. Bands 6 and 7 and all positions beyond 639 are available. Bands 8 and 9 are also available if F[20:29] are zero. Impose T,D,A on these increments, with no restriction on their ranks or interaction. For the actual directions one finally restores B₀ beyond 639 as in localouter.md. Equivalently impose just the image in the quotient by the corrections and project to the two target bands.

Here are three choices for the output to test.

1. Test both products together, over the prime field of output dimension n=256.
2. Test each product on changes in its own band and the correction bands, n=128.
3. Test each small sign of each product separately on pure-sign changes in that band, n=64. Corrections outside that band need not have pure sign.

On each target band used in a test introduce 128 ordinary setup vectors u_{s,t}, 0≤s<32, 0≤t<4. At ordinary offset

    32s + 16 floor(t/2) + 2a + (t mod 2)

put the setup increment 16ᵃ u_{s,t} for a=0,…,7. Denote by V the resulting allowed vector space of u after the preceding linear restrictions. Before restrictions this leaves 16384 prime-field variables per band, or 8192 in the single-sign test. No E-linear subspace of the kernel is required.

For an array w of 32·128 elements of E define L(w) on V by pairing each u_{s,t} with the ordinary packed vector of the t-th components of w[s,i], 0≤i<128, and summing the products in the test's codomain. This is prime-field linear in w. With w given by the 32 actual openings the map is exactly the target change. Indeed the setup weights recompose the eight balanced digit planes on each 256-word group, and packing is linear over the prime field. The 32 openings here depend only on X₁[0:32], fixed before setup.

Write the opening polynomial in its twelve E point variables as

    w(p)=Σ_S v_S ∏_{j∈S}p_j .

Its 4096 vertex arrays are X₁[s,c][16i+h] at vertex 16c+h as in [pencil12.md](pencil12.md). Compute v by ordinary multilinear differences. For each S stack the four linear maps L(e_t v_S) for a basis e_t of E over the prime field, obtaining G_S with 4n rows.

**Fixed rank test.** Choose S such that G_S increases rank by 4n over all G_R with R strictly containing S. It suffices that one inclusion-maximal nonzero G_S already has rank 4n. This is a finite matrix check before observing the L1 point and can be different in every test. Only 4n independent directions in V need be witnessed. The criterion permits opening polynomials supported on a single Boolean face, including the case where some axis value makes the entire row zero.

## Price of the opening test

Restrict V further to kill all the indicated strict supersets and take a linear section of G_S. If S is empty, every remaining term vanishes except the chosen constant, giving the result with no charge. Otherwise write d=|S|. Freeze the variables outside S. In S choose one coordinate x and freeze all the other coordinates' differences from x. Conditional on these differences x remains uniform in E. The map L(w(p)) on the section is a matrix polynomial in the four prime-field coordinates of x, of total degree at most d. Its degree-d homogeneous part is L(xᵈ v_S). By the section property this has four successive blocks, each a scalar component of xᵈ times the n-by-n identity.

Over an algebraic closure the four embeddings of E give invertible linear coordinates z₁,…,z₄ on the scalar extension of the four prime-field coordinates of x. Equivalently take coordinates in E⊗algebraic closure, a product of four fields by separability. Composition with each embedding is a linear combination of the four components. Take the corresponding linear combination of the four matrix blocks for each embedding. Each resulting square matrix has leading part z_iᵈ I. Its determinant has leading part z_i^(nd). Rank failure forces all four determinants to vanish.

There are at most (nd)⁴ common zeros. Indeed modulo these four determinant equations any monomial with exponent at least nd in one variable reduces to terms of strictly lower total degree. The quotient is spanned by at most (nd)⁴ monomials. Any finite set of distinct common points gives independent evaluation functionals there, by taking products of affine forms separating each point from the others. This bounds the cardinality without a genericity assumption. The argument applies also to the original prime-field assignments under the invertible change of coordinates.

Thus after averaging the frozen data, the union price is ≤(256/n)(12n)⁴/Q. It is below 2⁻⁸⁷, 2⁻⁸⁴, 2⁻⁸¹ at n=64,128,256 respectively. This calculation is before L1 proposal selection. The bad point event can be retained in the non-M high comparison, and charged by its own later bound. At every remaining point the real affine directions give the required independent M products through all the other M readings, as claimed.
