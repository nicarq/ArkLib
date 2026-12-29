# Short binary representatives of a common projective point

Put q=2³²−99 and n=2048. In either big sign field K with X¹⁰²⁴=±ι and ι²=−1, project a binary word of length n by polynomial evaluation at X. Take 31 such words. Partition the nonzero arrays by their projective point in K³¹ and put the zero array in its own class. Under the uniform binary law, **even after a density increase by q⁸⁹(2³²/q)²⁰⁴⁸**, the mass on classes of size greater than 2¹⁶⁷⁰ is below **2⁻¹¹⁰⁰**. This is a size bound only for typical classes. Use [bitline.py](bitline.py).

## From a projection to an exact product

Take two arrays u,v in a common nonzero class. A single binary slot is recovered from its projection by pairing the two halves and using ι²=−1. More generally

    uᵢ vⱼ = uⱼ vᵢ    in ℤ[X]/(Xⁿ+1).

Indeed this holds on the tested sign, and after negacyclic convolution each coefficient of the difference is at most 2n in absolute value. The squared sum of two such coefficients is below q. Thus the sign relation forces both to vanish as integers.

The rational algebra ℚ[X]/(Xⁿ+1) is a field by Eisenstein after translation by one, since n is a power of two. Consequently v=c u with a single multiplier c in this field. We orient each unordered pair to ensure c can be reduced modulo four. Here are the details.

Use the ring of polynomials modulo Xⁿ+1 with rational coefficients of odd denominator. Put π=X+1. Modulo two this is the truncated polynomial ring in π, with πⁿ=0. In the odd-denominator ring πⁿ is twice a unit, because the translated relation expresses πⁿ/2 as a polynomial whose constant term is odd. Any polynomial invertible modulo two is a unit here by inversion of its multiplication matrix, which has odd determinant modulo two. A nonzero binary word of order d in π modulo two is πᵈ times a unit. Indeed lift the expression modulo two and absorb the multiple of two into a multiple of πⁿ, where d<n.

Orient from the array with the smaller minimum order among nonzero slots, breaking ties arbitrarily. Fix a minimum-order slot i of the initial array u. Then vᵢ is nonzero and has order at least that of uᵢ. It follows that c=vᵢ/uᵢ belongs to the odd-denominator ring, as required.

## How many multipliers can carry one array to another

Write M for multiplication by c modulo two, a binary circulant matrix. Put m=640. Call M good if the first m rows restricted to either half of the input columns have row rank m. There are at most

    2 · 2ᵐ · 2^(n−n/2) = 2¹⁶⁶⁵

exceptional first columns. For each nonzero binary relation on these m rows and either half, its vanishing gives n/2 independent linear equations in the first column. Indeed these are consecutive shifts of one nonzero pattern of length at most m. After a cyclic relabeling the supports fit without wrapping, and the leading positions are distinct. For fixed u and i, the value M already determines the entire binary vᵢ, hence c and v. Thus the number of outgoing pairs using exceptional M is at most 2¹⁶⁶⁵ per initial array.

For a good M and fixed c, take an independent uniform binary word x. If c x is binary then the upper bit modulo four of each of its first m coordinates vanishes. In a row of the matrix of c modulo four write the entries as aⱼ+2bⱼ with binary aⱼ,bⱼ. This gives an equation over the binary field

    Σⱼ bⱼ xⱼ + Σ_{j<k} aⱼ aₖ xⱼ xₖ = 0.

In the sum of these quadratic forms with weights w in the binary m-space, the polar matrix has cross block M₁ᵀ diag(w) M₂ where M₁,M₂ are the two restricted matrices. Its rank is at least the weight of w by the two full row ranks. The absolute bias of this quadratic form is at most 2^(−weight(w)/2). Indeed squaring the bias and differencing leaves zero character average unless the increment is in the radical of the polar form. Character orthogonality over all w now bounds success by

    ((1+1/√2)/2)ᵐ < 2⁻¹⁴⁵.

## The class count

For each of 31 choices of i, 2ⁿ choices of uᵢ and at most 2ⁿ good M, the multiplier c is determined if it exists. All remaining 30 initial words independently cost the preceding bound. Thus the number of oriented good pairs is at most

    31 · 2^(31n) · 2ⁿ · 2^(−30·145).

A class of size L>2¹⁶⁷⁰ contains at least L²/4 good pairs by subtracting the exceptional outgoing bounds from the number of unordered pairs. Sum this inequality over the large classes and divide by 2^(31n). The resulting bound survives the stated density increase by the rational check.
