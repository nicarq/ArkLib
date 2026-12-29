# Fourth moment using all 128 rotations of each actual response cell

Keep the scope, nomenclature and common exceptions of actual.md. The norms here are in L⁴ for the same submeasure. For m=0 take 9520 in either row.

    m           1     2     4     6     8    10    12    14
    D−4816   2041   867   613   603   602   601   601   601
    M−4816   6715  4328  2572  1804  1374  1107   931   812

In a physical column add the four entries at their actual addresses plus 264 to bound the L⁴ norm of Yⱼ−19000. In particular m≥12 throughout implies the expected weighted40 fourth-power correction is ≤5·3328⁴/10¹⁶<.062. This does not give a 136-bit price for its upper tail.

Expand the fourth power of a weighted sum in d or y. Suppose there are r distinct rotations with one frequency per rotation after collecting repeated positions, including possible zero labels. Apply actual.md through the cylinder estimate to the linear combination of all r frequencies. Each independent letter block is used at most 2r times. Apply Finner with that exponent, so the positive definite kernel before taking roots is now

    G(a) = exp(−rmk sin²(θa)/n).

At a given optional tap, mark any rotation sharing a packed block with another. In the nonnegative spectrum of G bound the joint characteristic of all marked blocks by one. The unmarked blocks are independent. Use Hölder on that spectrum with q the least even integer ≥r and unit inputs filling up to q factors. Each unmarked rotation at frequency h therefore contributes a factor

    [ E G(h Σ_{i=1}^{q/2} (Xᵢ−Xᵢ′)) ]^(1/(2rq)),

where Xᵢ are independent copies of its packed coefficient. Indeed the q-th absolute power of a single characteristic is represented by this independent difference sum. This handles arbitrary signs and detects both positions of an exceptional packed pair.

Of the r distinct rotations let u have a particular residue modulo 32. Each of those rotations can be marked at no more than 32(u−1) taps and only on paired positions. As in actual.md bound each leg by

    U_{u,h} = max_{s=n−96,32} (A_h^s B_h^max(0,n−s−32(u−1)))^(1/(2rq)),

where A,B are the displayed single and paired expectations before the root. The log price is affine in s on this interval. For the six cylinders n≥100. When u≤3 the second exponent stays nonnegative before clipping since n−32−64≥0. When u=4 that exponent stays nonpositive since s≥n−96. For q=2 or 4 the sum in A has one or two independent differences of uniform digits, and B has two or four.

For powers i=1,…,4 and f=d or y put v_{u,i}=Σ_h |hat(f^i)(h)|U_{u,h}. At fixed r one residue of weight a then gives the polynomial in z and t

    1 + Σ_{u=1}^r binom(4,u) t^u (Σ_{i=1}^4 v_{u,i}(az)^i/i!)^u.

Take eight copies at weight one and 24 at weight two. The fourth moment contribution is bounded by 24 times the coefficient of z⁴tʳ in their product, accounting for all ordered terms. Sum over r, then over cylinders. For the cylinder tail use the fourth power of 224 times the original Fourier absolute sum by submultiplicativity. Restore the single grid density ρ. Finally the removed parity term has L⁴ norm ≤√(21·112)<49 by actual.md and its pointwise bound 112. Run fourpositions.py with original/l3 on PYTHONPATH. All bounds in the two rows use rational upward rounding and integer roots. The extra decimal column is a diagnostic only.
