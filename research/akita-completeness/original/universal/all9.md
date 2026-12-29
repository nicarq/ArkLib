# Row 9 with the second compression

Use the T-lift of all8.md at a fixed nonzero request, before the setup. No independence between native coefficients or packets is assumed. The following statement for **all ten T₂ products on X₂ row 9 together** is on the true ideal tape. It differs from all8.md in requiring one further test on the reduced root products. Input-only sufficient conditions are included.

At fixed native reading T let Y=(F,G)=(red B₀,red D₀), using all eight B₀ slices, and d its scalar rank. Work on the union of setup slots in all8.md, which are free given T. Use the following test before seeing Y.

1. The rank of Y on slots outside [0,4) is still d.
2. Hold [0,4) and consider the dual row space of Y on the remaining positions. Keep only vectors supported in the ten T₂ bands, obtaining L. This is a degree-256 submodule of rank ≤9 per degree-256 sign. If L=0 the test is finished.
3. For each band b write Jᵦ for its local big positions u≥9. Let Lᵦ be the projected space on the band, excluding the held positions. Call a band suitable if restriction to Jᵦ is injective on Lᵦ. Require that **every nonzero vector of L** admits some suitable band b and some degree-256 sign on which the following matrix has scalar rank ≥80. Use one row for each 256-word chunk of Jᵦ. Project that chunk of the vector modulo X¹²⁸=±ι, ι²=−1, and take the 128 coefficients in its monomial basis.

Outside joint exceptional mass below 2⁻¹⁸⁵ on the test, the ten products project simultaneously onto the uniform field grid, with the same nonnegative upper comparison as suffixrows.md. This does **not** price failure of the test in general. One may retain T, the proposed masks and root endpoints, Y, the first four setup slots and the first B compression reduction, before using the comparison. It does not retain other images, all of X₁ or the rest of X₂.

Two sufficient cases are particularly simple.

* If Y has full **attainable** rank off the ten bands, then L=0. This need not mean all its individual outputs are independent. For example if all native rows are identical nonzero packets of 2560 big slots and the T-lift holds, the eight B multipliers coincide. The digit stream repeats every eleven big slots. The root opening repeated across blocks makes the D stream periodic with the same period in big slots as well. Thus the Y directions on [640,1408) realize all changes. These are repetitions in multipliers on the same tape.
* Suppose d≤256 and some active g has a whole setup run either outside [0,640) or within Jᵦ of a single band. This includes arbitrary sparse placement in a single B₀ slice when the root opening vanishes, subject to that one layout condition and the T-lift. Under the stated rank bound the test is then paid within the same 2⁻¹⁸⁵, as proved below. The rank bound itself may be required as a hypothesis if it does not follow from the input.

## Compression and entropy before the rank test

Fix the prospective L1 masks. Hold Y, U on [0,4), and red V from the first B compression in StockFold.compression. They determine both second compression products since the second products use only two big slots each. They determine red W from the first D compression. This fixes X₁ row 109 at columns 192,…,213, the only columns needed for row 9. In that interval the remaining root suffix consists of the last 256 bits of the B compression reduction, the 4096 bits of the D compression reduction, and both second upper quotients. All other X₁ entries feeding this row are already fixed at T. The low L1 plane at u=6 is column 194 and recovers both second upper quotients by the odd-mask inversion of suffixrows.md. The multiplier on Jᵦ is fixed at T and the prospective mask alone since the suffix ends before column 195.

First ensure that U[0,4) and red V are independent uniforms given T,Y on the good comparison. The first assertion follows from condition 1. Use the two cases of all8.md, namely k=1 free whole B slice and d≤512 if rank F=256, or k=2 free whole B slices and d≤2304 otherwise. As there one active packet gives a nonzero B multiplier except at cost q⁻²⁰⁴⁸. To test red V on the directions preserving [0,4) and Y use the last 28 bit planes of those slices. They have 56k distinct 128-word multipliers. A nonzero reduced dual acting on s=1 or 2 small signs forces ≥56k·64s−d independent scalar constraints on those bits. Indeed restrict the setup changes to these positions and preserve Y, losing at most d ranks. This space of directions depends only on T. On the binary extension of the k independent slices each pivot costs a bit, at density below two. A union over 2q^64 or q^128 duals gives the first V estimate in all9.py.

At fixed T,Y on the successful comparison, the negative bits of red V are therefore 128 independent 32-bit strings at density ρ^128, independent of the first two slots. This is only a marginal for bounding the next exception. The second B high has 63 nontrivial field coordinates. Its rank on the first two slots is 63−l, where l is the minimum count of trailing zero coefficients among its 64 bit polynomials of length 64, capped at 63. Indeed for maximum degree t among those inputs the high product can occupy only its first t positions, and one degree-t input gives rank t by triangularity. Hence the probability of **any prescribed second B high** on these paths, even with the first two slots subsequently used in other readings, is at most

    ρ^128 Σ_{l=0}^{63} 2^(−64l) q^(−(63−l)) < 2 q⁻⁶³.

We use this before observing red V or those slots, for a candidate depending only on T and the mask. In particular the portion of the multiplier at u=6 cannot be all zero except at this cost. All statements involving unpacking use the passing indicator first.

## Excluding a first compression dual

Work on the actual leaf preserving Y, the first four setup slots and red V. If projection of the ten target products fails, a nonzero tuple of target duals pulls back to a linear combination of the earlier equations. On slots outside [0,4) this means the pullback lies in the Y row space plus the transpose of some red V functional μ. There are no remaining equations from T since its correction is outside the union in the statement. We first exclude **any** such identity with μ nonzero.

Use only big positions u=9,…,31 of band zero. Here the target multiplier is fixed at T and the proposed mask. Project to one small sign where μ acts nontrivially, divide by that functional using the field pairing and allow an arbitrary ratio to the target functional, at cost q^64. The projected V bit stream lies in the sum of a fixed translation and a space of dimension ≤d, all determined at T before observing Y. Each projected scalar bit pair takes at most four values and determines the two bits. This statement is for ordinary uncompressed binary inputs of length 128, and needs no packing formula. Thus each fixed ratio permits at most 4^d arrays. In these positions 23 full bit planes of k independent B slices are present. The exceptional price including signs and density is at most

    4 q^64 4^d 2^(−23·256k).

Both the preceding rank and this bound use earlier marginals and may be added. On their complement any annihilator of the target products has pullback in L.

## Changing the degree of the product

The following argument rules out an annihilator with a nonzero member of L. A zero member is impossible when u=6 has a nonzero cell since it is a unit. At fixed T, the space L is known independently of Y and the first prefix. It is invariant under degree-256 shifts because the reduced multiplications have that property and only entire chunks were removed. Its rank per large sign is at most nine since restriction and taking a submodule cannot increase the sign dimensions of a module generated by nine outputs.

Choose a suitable band b and a sign as in the test. Let α be the large root with α^128=±ι in the degree-128 extension E. For a target dual λ on this band, write the 128 scalar dot-product coefficients as a polynomial of degree <128. If x is one target multiplier cell, its pullback is the coefficient vector of the degree-128 negacyclic multiplication of λ with x*(X)=x(X^−1), reduced using X^128=−1. This follows by transposing the signed cyclic shift. For each adjacent pair in Jᵦ write

    vⱼ = x₂ⱼ* ± ι x₂ⱼ₊₁* ,

a length-128 vector known at T and the mask. The large-sign projection of the joint pullback on that chunk is the value at α of the small negacyclic product of λ with vⱼ.

The bilinear form (a,b) ↦ (a b mod (X^128+1))(α) is **nondegenerate over E**. Indeed if b is in the right radical, every shifted representative evaluates to zero. The evaluation after one shift equals α times the preceding evaluation minus (1+α^128) times the preceding top coefficient. As 1+α^128≠0, every such top coefficient must vanish, forcing b=0. Thus the matrix of these linear tests on λ has rank equal to the rank of the rows vⱼ, even after extending scalars. The candidate pullback vector on these chunks, written by monomial coefficients of its entries in E, has scalar rank at most that same row rank by linearity over the base field. The test therefore forces rank ≥80.

The pullback projected there must lie in a subspace of E-dimension ≤9. Its inverse image in the 128 coefficients of λ over E has dimension ≤128−80+9=57. Restricting those coefficients to the base field leaves at most q^57 choices by pivots. This reduction is essential because the unconditioned target has q^128 duals. For each choice the **whole** pullback on Jᵦ is known without the compression readings. Suitability fixes it on the rest of that band outside the held prefix as well. Since λ≠0 this determines the target cell values at u=6: a nonzero difference of possible packed cells is a unit and cannot give a zero pullback. By the recovery step this prescribes a single candidate second B high. Taken together, the zero and nonzero cases cost at most

    (1+20 q^57) · 2 q⁻⁶³.

The bound is prior to choosing an actual red V or setting the prefix. It does not condition the second B high on a projection identity.

## A whole active run when d≤256

Choose the packet in the statement before setup. Its slice supplies rank 256 from that run alone except when the packet vanishes. Therefore d=256 and the Y row space is generated by that one slice. Its rank is attained off [0,4) and the exterior case already gives L=0. For a run in Jᵦ the band is suitable, since the slice has a unit on that run. Every nonzero global coefficient multiplying the slice is nonzero on some sign.

For the chosen packet the degree-256 chunks include eighty lower digit polynomials from eight consecutive 256-word groups of one uniform T reading. In either large sign their projections are eighty independent length-128 vectors of independent 64-valued scalar pairs on the 32-bit grid. Their rank is 80 except with probability at most 2·2·80·2^(−6·49): at step i≤79 membership in a fixed i-space forces at least 128−i pivot complements. One factor two pays both signs and the other pays the grid density. Reversal in the transpose merely exchanges signs and applies a fixed invertible linear transformation. Multiplying by the nonzero dual on the chosen sign also preserves scalar rank. This proves condition 3 in this case.

Run python3 -B all9.py alongside suffixrows.py. The price includes the prospective L1 comparison factor and requires no selected L2 comparison. On the surviving actual leaves the ten image products are simultaneously uniform, with grid density less than 1.001 including that selection factor. Unrelated indicators are dropped after their needed implications, as in suffixrows.md. No simultaneous marginal with another response row follows.
