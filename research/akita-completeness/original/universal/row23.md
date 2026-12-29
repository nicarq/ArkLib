# Ten images of row 23

Use the setup, notation and preceding facts in ten.md. At total sign deficiency ≤10 of the first 82 native rows, all ten T₂ products of row 23 jointly have variation <2⁻²¹⁷ from the uniform field vector, with the same scope as that result. This allows arbitrary queries, including cases where every fixed opening in this row vanishes. Run row23.py.

The first 704 cells of row 23 are from products 60,…,65, of which the first five have fixed multipliers in S₁. The other 320 cells are from products 66,67,68. For products 65–68 the raw T₀ sources touch just rows 0 through 81. Take these as G, let T=M_G U, and use K=ker M_G as in ten.md. The source of product 65 is fixed on its first half and known from these readings on the other half.

For a nonzero dual λ on the ten outputs write the character phase as

    ⟨V(U),X⟩+ψ(U),

where X denotes the last 320 packed cells, V is the fixed tape map for only those positions, and ψ uses the first 704. After exposing the six products 60,…,65, ψ is a scalar **linear** map of U with the first 704 multipliers frozen. These six products need not have a uniform law. Test the same threshold 9·1024+5175+1 on either pure big sign of V restricted to K. All choices of rank regime precede exposure of T.

Use the sign rank argument of ten.md, for products 66,…,68 only, after the first six product equations. On a tested sign one has m=256−82−8=166. In the small rank case preserve V and also the scalar map ψ. Use L≤9·1024+5175 after this extra equation. In the large rank case neither is needed for the initial rank check. To avoid any assumption on the dependence of ψ on the fresh digits, take a union in the rank test over every possible value of the six earlier products, at cost ≤q^(6·2048). For each such value, ψ has fixed coefficients. The earlier multiplier rows are exposed in the increasing order of raw digits as in ten.md. Each test thus has net price at least

    floor((16(1024m−L)−2m·256)/3)−11·32768−6·65536 > 47800

bits. Here ten sign deficiencies and one sign dual are both included. The density two and the six individual tests give failure <12·2⁻⁴⁷⁸⁰⁰. The union permits the actual ψ on every good T. Conditional on T and the first six products, the last three are uniform, also given V(U) and ψ(U) in the small rank case. In the latter case unobserved values have the actual affine conditional law, since ψ is fixed as a linear map at this point in the tree.

For large rank after holding all nine products, also hold the single ψ value. This costs at most one more scalar rank, leaving rank ≥5175 for V. The relevant direction space is determined by T and the first six readings before the three exposed products. The large rank calculation of ten.md therefore costs at most 2·2⁻²⁰⁷⁰⁰ plus the test failure.

For small rank replace the last three products by independent uniform ones, paying twice the failure for the normalized character. Call the new packed cells X*. Conditional on the original U the contribution of ψ is a unit complex phase, so the remaining bound is

    E_U | E_{X*} χ(⟨V(U),X*⟩) |.

Its square is at most the probability that two independent X* copies coincide. Indeed Cauchy gives the expectation of the squared modulus. Integrating U first makes that integrand vanish unless the difference of the two copies gives a zero dual on the tape. Any nonzero difference cell is a unit, since its coefficients have magnitude ≤32, so all differences must vanish. Each fixed value of X* costs ≤2·16^(−128·320) by the digit grid bound and invertible packing. The square root suffices. The two character prices therefore fit the final calculation in ten.md.
