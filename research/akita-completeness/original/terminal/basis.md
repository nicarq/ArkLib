# L3 at a fixed-contribution ceiling of 9,500

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Use the hypotheses and conclusion of [first.md](first.md) with g=32, a=61/8 and N=9,500. The same joint bound **below 2⁻¹⁴⁵** holds. The earlier exception 2⁻¹⁵¹ in that calculation covers the donor comparison. Separate costs for establishing the group and norm tests must still be added. Use the following two improvements in place of its separation and P₄ estimate. Numerical checks are in basis.py, run beside first.py and early.py.

## Four unchanged rows

Write P₄ as the product of the nine individual row factors Aᵣ of eight opening prices each. Rows 10,…,13 stay fixed when varying the T₀ words of first.md. Indeed rows 10,11 end the 12 full rows of Z₁. None of the complete triples selected in the first ten rows crosses into them. Rows 12,13 contain exactly the openings of S₁ rows 0,…,63, since one such opening occupies 32 cells. The varying S₁ positions are in rows 66,…,76. The four unchanged rows need no T₁ or later values.

Take t=57/100. Apply generalized Hölder at the same stage as in first.md. Use weight t/4 on each of the four expectations of Aᵣ^(4/t) P₅^(1/t) with the new good indicator of first.md. Use weight (1−t)/5 on each of the five remaining expectations of Aᵣ^(5/(1−t)) with that indicator dropped. These factors recover exactly the required product. The choice among remaining labels is fixed independently of the L2 point. In each of the first four expectations make the T₀ comparison and integrate P₅ conditionally. The upper bound in first.md is uniform in all remaining data on the good set, so remove that restriction after integration and estimate Aᵣ at the original uniform L2 point. The first four factors together retain the same C₅ and density payments as first.md. All other restrictions on the L2 point have already been dropped in these estimates.

## Four uniform words in a packed pair

Take one row, with exponent s=4/t or 5/(1−t). Let U=U₄ from first.md. As in [early.md](early.md), Jensen over its sixteen lane pairs bounds the required expectation by the largest bound for one pair, with the digit-plane energy in that pair given by 28 times the sum of its eight digit squares. This uses the constant weight within each pair, and row weight 224. We next apply Jensen over subsets of **four** words in the pair, with energy 56 times the sum of the four squares. A distribution with inclusion probability 1/2 for every word suffices. Its choice may depend on the point coordinates other than one still to be integrated.

At fixed input entries, if both logical lanes are constant polynomials then each word has magnitude at most 16 from a Boolean vertex. Otherwise choose an axis whose K derivative vector is nonzero as a polynomial. At fixed remaining axes the eight outputs are affine in this axis. Their eight linear parts are trace forms of K coefficients of total degree at most nine in the other axes. Charge at most 72/Q for any coefficient that is nonzero as a polynomial to vanish. Away from that set the derivative image has the following structure.

Set R=F_q[X]/(X⁸+1), where X represents the stride-16 shift on this pair. Write bar for X↦X⁻¹. The fixed space of bar is the embedded K, with basis 1 and Xⁱ+X⁻ⁱ for i=1,2,3 as in Stock.basis and Stock.embedded. The linear image in R of the varied axis is a four-dimensional space V=vK for nonzero v in R. Indeed embedded multiplication is the ring action of K. All nonzero elements of K act invertibly. The coefficient inner product is the constant coefficient of u bar(w). The element D₁=X−X⁻¹ is a unit, since X²−1 is coprime to X⁸+1. Thus V⊥ = D₁V, as each such product pairing is the constant coefficient of an anti-invariant element. Both spaces have the property

    u bar(w) = w bar(u)   for every two members u,w.

First suppose all eight linear parts are nonzero. Then V⊥ contains no monomial. Neither does V, since XʲK has a zero at position j+4 modulo eight. In either space, the dimension supported on any three positions is at most one. Otherwise elimination gives two members aXⁱ+bXʲ and cXⁱ+dXᵏ on three distinct positions with all coefficients nonzero, because no monomial is possible. Their displayed identity forces

    bc D_{j−i} + ad D_{i−k} + bd D_{j−k} = 0,    Dₕ=Xʰ−X⁻ʰ.

Each D here equals up to sign one of the four independent D₁,…,D₄, indexed by cyclic distance. The three distances cannot all be equal. Three equally spaced positions of equal pairwise distance would require 3h=0 modulo eight for a nonzero h, taking the other two positions at ±h from the first. Hence at least one term cannot cancel.

It follows for each space that the dimension supported on a set S of at most four positions is ≤|S|/2. For one or two positions use absence of monomials. For four positions a dimension of at least three would leave dimension two on three positions after imposing one zero. Thus the rank of projection of V onto any S is at least |S|/2. For |S|≤4 use the bound on V⊥ supported on S and subtract from |S|. For larger S subtract the bound on V supported on the complement from four.

Consequently the all-halves vector lies in the convex hull of the indicator vectors of four-coordinate bases of V. To see this, order any real weights decreasingly and greedily take independent coordinates. At each prefix the number taken is its projection rank, at least half the prefix size, and the final size is four. Summation by parts gives weight at least the all-halves weight. Finite-dimensional separation proves the assertion. Use this distribution for Jensen. Each chosen projection gives four uniform independent field words at any fixed translation.

If a linear part is identically zero as a polynomial in the other axes, V⊥ contains its coordinate monomial Xʲ. Hence V⊥=XʲK and V=X^(j+4)K, using the anti-invariant unit X⁴. The image has one zero coordinate j, one singleton j+4 and three disjoint pairs of equal or opposite coordinates. Choose one of each pair uniformly and choose either the singleton or the zero coordinate equiprobably. With the singleton one again has four uniform independent words. With the zero coordinate one has three such words, together with a word depending only on the other axes. After integrating the three words uniformly in translations, drop the previous point restriction. This fourth word is either constant of magnitude at most 16 or uniform except on a set of measure ≤9/Q by the single-word derivative argument of early.md. In detail, a nonconstant word admits some axis with a trace slope not identically zero, and that slope vanishes on at most 9/Q of the other axes. This second choice of axis occurs only after the previous integration has removed the other three word factors.

## Row and total charges

With independent dᵢ uniform on −8,…,7, put

    m(n,r)= E 2^(s U(56(r+Σ_{i=1}^n dᵢ²))),
    W(s)=η⁴ max( m(4,0)⁸, m(3,64)m(3,1)m(3,0)⁶,
                   2^(s(U(14336)+U(224)+6U(0))) )
          + (81/Q) 2^(8s U(14336)).

The three alternatives use the complete radix-16 grid, one constant word with first two digit magnitudes ≤8 and 1, or eight constant words. All bad-point costs use the deterministic energy cap. This proves E Aᵣ^s ≤ W(s), uniformly in each row's input before observing the L2 point. Use C₄=t log₂ W(4/t)+(1−t) log₂ W(5/(1−t)). The certified bit bounds are

    N      B         C₄          C₅          .975ag−B−C₄−C₅
    7500   35.51416   9.5275243  25.433856   167.4244597
    9000   41.78072  11.734471   31.248312   153.136497
    9300   43.31024  12.3555166  32.944632   149.2896114
    9500   44.38888  12.8238024  34.228728   146.4585896

The T₀ comparison density satisfies η^(2048·1024)<1.05. Thus in the final error expression of first.md use 1.05·2⁻¹⁴⁶ in place of the main 2·2⁻¹⁴⁸ term, retaining all other terms. The result remains below 2⁻¹⁴⁵. The smaller ceilings provide additional room only for this main Markov term.
