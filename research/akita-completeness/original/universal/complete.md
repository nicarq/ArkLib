# Full suffix from the weak root lift

Use the input hypothesis of suffix.md. On arrival at S₂ **all 45 products T₁[65:110]** can be replaced by independent uniform field products simultaneously, with all remaining S₂ entries unchanged, except on joint mass <2⁻¹⁸². The retained data include those in suffix.md, now with all A₁, B₁ and D₁ readings of that proof together, before L2 selection. This is a dominating comparison on good affine leaves. The earlier rank tests through this comparison have combined price below the stated allowance. No point restriction, rank of F, or root opening hypothesis is required. This result removes the need for windows in cover.md. Run complete.py alongside suffix.py and extraction.py.

## A shortening bound for common polynomial kernels

Set c=256, h=8, D=hc, q=2³²−99. On n big slots of D coefficients, write each polynomial as h consecutive chunks of c coefficients. Consider a homogeneous linear direction kernel K given by any number of the following constraints with fixed multipliers:

* sums of products on the big slots reduced modulo 1+Xᴰ,
* sums of products on chunks reduced modulo 1+Xᶜ,
* full formal sums of products on big slots or on chunks.

Here each individual sum is set to zero in its ring or as a polynomial, with no coordinate omitted. A padded last zero of a formal product is immaterial. These are constraints on increments after the multipliers are fixed. Suppose K has dimension at least k. For 0≤l≤c let K_l be its restriction to degree <l in **each** chunk, using top-zero padding to interpret all constraints. Then

    dim K_l ≤ (l/c) dim K.

Indeed multiplication by X in every chunk maps K_l into K_{l+1} for l<c. It is ordinary multiplication on each whole slot too, since nothing spills across a chunk boundary. The converse holds on its image by injectivity on formal outputs and invertibility modulo each ring polynomial. Thus for 1≤l<c,

    K_l ∩ X K_l = X K_{l−1}   inside K_{l+1}.

It follows that the dimension sequence is convex, and it starts at zero.

For a nonzero homogeneous divisor G of degree r<128 let g=G(X,1). Say a chunk vanishes modulo G when its homogenization to degree c−1 is divisible by G, including the condition at infinity. The kernel of projection of K to all chunk remainders is then exactly g K_{c−r}. Indeed dividing each chunk returns a unique polynomial of degree <c−r. Conversely multiplying each by g gives the ordinary product at both widths, injective on formal constraints and invertible on both reduced constraint types. The latter uses the CRT degrees 128 and 1024, so no nonconstant factor of g can be a ring factor. The rank of the chunk projection is therefore at least rk/c. The same lower bound applies to testing every chunk with a rank-r Hankel matrix of width c, by the homogeneous kernel computation of rank/tile.md.

For a test on **whole slots**, suppose K is given by at most p reduced big equations and d other scalar constraints of the allowed types. The projection modulo G on the n whole slots has rank at least

    ceil((n−p−d/c)r).

To prove this, write S for a signed rotation of chunks within every big slot, i.e. big-ring multiplication by Xᶜ. Impose the constraints also on S^a u for a=1,…,h−1. The big reduced equations are automatically preserved. The rotated constraints are again sums of products on chunks with fixed multipliers, since rotations permute chunks with signs and a formal big sum can use multipliers X^(ic) times its original multiplier at chunk i. This last formulation permits a longer fixed multiplier, which does not affect shortening because the outputs are complete formal sums. The resulting invariant kernel K* has dimension at least (n−p)D−hd. It is S-invariant since S^h=−I.

The h whole-slot projections of S^a u modulo G together detect all chunk remainders. For one slot, if P is its ordinary polynomial and P' that of the rotated slot, then

    Xᶜ P−P'=(Xᴰ+1) u_{h−1}.

Thus the finite factor g divides each chunk if all rotated whole slots vanish modulo G. If G has multiplicity b at infinity, the top b coefficients of each rotated slot vanish, giving the top b zeros in every chunk because b<c. Both statements together give chunk divisibility. The converse follows by ordinary multiplication by g on chunks shortened by r. The joint projection on K* therefore has rank at least (r/c)dim K*. Its h components have equal rank by invariance. Dividing by h and using K*⊆K proves the bound. This argument treats mixed endpoint and non-endpoint divisors uniformly.

## Applying the bound before T₁ and A₁

Use the root comparison and full preliminary observations of cover.md: D₀, D₁ and the two early B₁ formal products, with d≤2044. Fix F as there. Add the other 44 raw T₁ products first using exactly the slot sets of suffix.md. No A₁ has yet been measured. The smallest remaining one-sign dimension before preliminary scalar costs is 26·1024, retaining over 16000 bits net in each estimate.

Use the anchor 66 and a prospective mask tuple. The transposition in suffix.md associates the T₁[66] and **entire** upper A₁ dual injectively with one width-D Hankel matrix; the term from the mask on T₁ is absorbed by a change of reduced dual. The multiplier on the new raw digits is a unit. On the n=208 directions use p≤109 and d≤2044 as above. For Hankel rank r<128 use the whole-slot estimate with its degree-r homogeneous kernel form supplied by rank/tile.md. At rank r≥128 use the two-sign projection estimate of suffix.md. This gives scalar equation rank at least

    R = 99r − floor(2044r/256)   for r<128,
    R = 99r − 2044               otherwise.

For a fixed dual, in every slot choose the same set of r digit coordinates spanning the one-slot map after mask multiplication. The columns at these coordinates across all slots still span after restriction to the allowed directions. At most 21r of them are top digits by the exact phase count. Hence the grid comparison of cover.md costs at least max(2R, floor((8R−42r)/3)) bits. The projective count ≤4·2^(32(2r−1)) now includes every dual, without any gap restriction. Before the factor four the minimum surplus is 199 bits. Summing and allowing the common grid density two and 4096 L1 proposals gives price <2⁻¹⁸³. This is a test at the prospective affine leaf, before the raw T₁ products and A₁ value are exposed. The L1 passing indicator is not used to assert any raw digit independence.

## Applying the bound after T₁ and A₁

Use the 136 big slots [80,216) of cover.md. The two late B₁ multiplier slices there use disjoint fresh T₁ products. Preserve the 110 reduced ring equations, the 2044 preliminary formal constraints and the entire formal product with z₁, adding 4095 scalar equations. This stronger kernel is independent of the new T₁ readings when their conditional rank is tested. The actual A₁ readings are also preserved.

For a pair of formal late B₁ duals let r be the larger of their individual Hankel ranks. Use the new raw digits of that slice alone for the equation count. If r<128, the chunk estimate gives rank at least 8·26r−floor(6139r/256). For larger ranks use 8·26r−6139 as in cover.md. There are at most 16q^(4r) tuples by the two individual homogeneous bounds including full rank. With four bits per pivot this has surplus at least 612 bits before the factor 16. Summing and paying density two costs <2⁻⁶⁰⁶. This proves surjectivity onto both full formal late B₁ readings on good leaves.

Consequently the actual A₁ and late B₁ formal readings can be substituted by independent field values before releasing the late T₁ grid, with deterministic final zeros. D₁ and early B₁ are still the earlier retained values. Both binary layers follow from these readings and the retained prefix. The remaining first-witness data, all early T₁ readings, the selected L1 mask and all S₂ positions outside the late T₁ rows are fixed by these data. Standard affine counting and the earlier test prices of suffix.md give the stated good-leaf comparison. This does not give freshness after L2 selection or any projection for T₂.
