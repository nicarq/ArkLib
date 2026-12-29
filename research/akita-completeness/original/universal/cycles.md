# Fifty outputs for several repeated native blocks

A nonempty word of P native blocks is repeated identically to fill the 1024 root blocks. Take P∈{1,2,4,8,16} and allow zeros, arbitrary dependencies and arbitrary dense entries subject to the ordinary coefficient encoding. At least one of the P blocks must be nonzero. Let r be the larger of the two native ranks on these P blocks. Fix any ordinary query and returned root proposal. On the original reached law the fifty T₂ products on X₂ rows 24,…,28 are jointly uniform on the stated good affine leaves, with joint exceptional mass **below 2⁻⁵⁴⁴**, as follows.

* For r=1,2,3 keep all observations in the first part of repeatfive.md with respective extra ring-rank allowances m=21,12,3. These include the entire X₁, all 43 interior T₁ products and the actual L1 response, opening, consistency, A₁ and D₁ readings.
* For r=4 retain X₁, the 43 interior products, L1 response, opening, masks and consistency. The A₁ and D₁ products and other T₁ values are excluded here.

Thus in particular **any** two alternating native blocks, at least one active, are covered. No rank or geometry on the far tail, or matching of setup multipliers, is needed. Run cycles.py with repeatfive.py.

## An eleven-phase calculation

As in repeated.md let big slots have D=2048 coefficients. Set L=11P and let dⱼ, 0≤j<L, be the eleven signed digit slots of each of the P consecutive native products T₀ concatenated. The common period in X₁ is L. All interior products T₁ on rows 66,…,108 depend on U only through the L sums Vⱼ over the first 256 slots by residue modulo L, once T₀ is fixed. Moving from one row to the next adds 256 modulo L to the digit indices. Because gcd(256,L)=P, there are eleven phases and their order repeats every eleven rows.

This rectangular map V↦Y to the eleven phase products is onto the eleven big rings unless on one big sign some eleventh root ω has, simultaneously for every a<P,

    Σ_{k=0}^{10} d_{a+Pk} ω^k = 0.

Indeed within each fixed residue modulo P the cyclic shift is a generator of the eleven-cycle. Diagonalizing the P circulant blocks with reversal over a common splitting field proves the criterion. The initial offset −16768 is divisible by P and merely rotates the cycle.

### Nontrivial frequency

Write ι²=−1 on the chosen sign. The degree of X on that sign is still 1024 over F_{q⁵}, since the original degree is 1024 and the fields have coprime degrees. Hence for every fixed coefficient position in the first half of a slot, the simultaneous equations say that

    f(ω)=0,   f(Z)=Σ_{k=0}^{10}(a_k+ι b_k) Z^k,

where a_k,b_k are the paired ordinary integer digits (negating b_k if needed). Each is bounded by four in absolute value. For ω≠1 this forces the eleven **integer pairs** to be equal. Here is an elementary justification avoiding any independence assumptions about different native products.

Take the integer matrix of multiplication by the same polynomial with formal i in the rank-20 algebra ℤ[i,Z]/(i²+1,Φ₁₁(Z)). In the monomial basis each entry has absolute value ≤8: reduce powers cyclically and eliminate degree ten by subtracting its coefficient. Hadamard gives determinant absolute value ≤160²⁰<q⁵. Modulo q, evaluation at i=ι,Z=ω is onto F_{q⁵} by the order of q modulo eleven. Its kernel contains the image of multiplication, hence that matrix has rank deficiency at least five modulo q. Therefore q⁵ divides the integer determinant, for example by eliminating rows over the local ring at q. The determinant is zero. Over the rationals the algebra is a field: use Eisenstein on Φ₁₁(Z+1) at the Gaussian prime 11, prime since −1 has no square root modulo eleven. Thus f vanishes in that quotient already over the rationals. Since its degree is at most ten, all coefficients coincide as claimed.

Applying this argument to all pairs implies d_{j+P}=dⱼ as actual signed digits, with indices cyclic modulo L. Fix any active native product. It is marginally uniform by the nonzero native slot unit argument of repeated.md. The slot equality shifts the digit stream by 8P chunks of width 256. In every scalar word of that active product the lower plane h=(10−8P) mod 11 now equals a top plane elsewhere. Here h<10. Each such lower digit must therefore be in [−2,2]. All 2048 tested lower digits are independent on the centered 32-bit grid, so the price is at most (2³²/q)²⁰⁴⁸(5/8)²⁰⁴⁸<2⁻¹³⁰⁰. This necessary event covers all nontrivial frequencies and both signs at once.

### Constant frequency

At ω=1 a simultaneous failure forces every sum of eleven paired coefficients to vanish as a pair of integers: both absolute values are ≤44 and 2·44²<q. In particular the sum of all digits of all P native products is zero. Since zero products contribute zero, some active product has nonnegative digit sum. Use its uniform marginal. For z=11/10 the ten lower letters on the centered grid are independent on [−4,3], and the conditional top is uniform on [−2,1] translated by at most one. Thus the probability for this product is at most

    (2³²/q)²⁰⁴⁸ · ((Σ_{j=−4}³ z^j /8)^10 (Σ_{j=−1}² z^j /4))²⁰⁴⁸ <2⁻⁵⁴⁹.

The top factor is the average over [−1,2]. Use a union over at most sixteen active products. The argument does not assume their independence.

## Retaining the witness and obtaining the fifty outputs

Use W, the L residue sums of setup slots in [0,1408) modulo L. They determine the root B₀ and D₀ formal products once T₀ is known. Indeed each B₀ slice starts at a multiple of 128 native products, and the B₀ digit multipliers have period L big slots. The opening digit multipliers repeat every 11P chunks, hence also after L big slots.

Hold the first 32 slots and W. All V sums still move freely: each residue occurs in [32,256) and can be corrected at the same residue in [640,1408). Observing the native products costs at most rD scalar dimensions, and observing the upper product with z₀ at most D−1 more. Thus the eleven Y values, on nonsingular T₀, have conditional scalar deficiency at most (r+1)D−1 given these readings. The affine projection bound is on this actual conditional law. There is no need to multiply any digit-screen probability by the number of possible values observed.

Use the first proof in repeatfive.md for all fifty outputs. The extra setup changes preserve W by the same exterior corrections. For the eleven interior products themselves keep their **eleven reduced equations** on the directions, rather than all L sums V. These ring equations are determined by T₀. Together with T₀ and the additional requested products there are at most 11+r+m big equations. The target-row calculation still has a five-term progression with step eight in phase numbering, since the eleven phases are simply indexed by the interior row index modulo eleven. For r≤3 the scalar cost 5370 applies. At n=56 the margin after the conditional density and local dual union is above 4000 bits for either number of active small signs.

For r=4, omit the upper product with z₀ **only from the pricing marginal**. The Y density then costs q^(4D). The actual directions still preserve this upper product and the two first root compression products, costing 2047+510 scalar equations. These linear maps are fixed by the request, root mask, W and T₀, so the rank test can be priced without the upper value or X₁. The active products use no X₁ suffix inputs. They are independent of the L1 proposal as formulas, and the stopping indicator may be dropped for the rank failure bound. The margin again exceeds 4000 bits. The other details, including the paired logical-coordinate count and the actual affine substitution, are as in repeatfive.md.
