# Row 8 through a prefix rank test at zero opening

Use the nonzero repeated native block of [high68.md](high68.md) with zero common root opening. No support hypothesis is needed. On the incoming setup require that 29 of the first 32 big positions can be varied arbitrarily through t,F[0:61], with corrections in the other positions. Equivalently deleting the 29 positions causes no rank loss of these maps on either big sign. One sufficient condition is that the **sum** of the two sign rank losses on deleting all 32 is at most three. Indeed restore the lost ranks by a pivot set on each sign and take the union. The test is before seeing setup.

This gives the intrinsic row 8 increment through all the predecessors in high68.md without any predecessor rank hypothesis, outside joint mass below **2⁻¹⁶⁰**. In particular one may replace the third test of that note by this condition in the zero-opening case, keeping its final high-product price. No condition on the moments at L4 is removed. See [broad8.py](broad8.py).

## A smaller allowed deficiency

Follow the comparison for zero opening of [sparse68.md](sparse68.md). Keep all t,F[0:61] instead of the short initial list. Every predecessor cell remains fixed because the highest F index seen is 60. The prefix corrections on the other three or fewer positions have binary multipliers independent of the 58 chosen multipliers. Indeed each of the 29 big positions uses one distinct bit plane of the common reduction, and its first two chunks give two independent length-128 binary polynomials. No other chunks of those positions are varied. The setup beyond the 32 positions contributes nothing to this compression. Thus, given the correction multipliers, the 58 contributions to the formal product V have the form

    x ↦ hᵢ x + Aᵢ x

for independent uniform binary forms hᵢ of degree 127 in homogeneous coordinates, with arbitrary fixed linear maps Aᵢ. The minus sign in the negative bits can be absorbed into hᵢ. The bit-grid density is below two and is paid only once.

There are at most 20 predecessors on the small sign. If the scalar codimension of the image in degree 254 is at most 23, the candidate estimate in sparse68.md gives

    2^(20·512+19·256+2·128) / q^(256+255−23) < 2⁻²⁵⁰.

It remains to check the codimension bound.

## Two ways to increase the dimension

At current codimension d, one new independent form fails to increase dimension with probability at most 2^(−min(d,128)). Indeed all h giving no increase lie in an affine translate of the space L of degree-127 forms whose products by every degree-127 form lie in the current subspace. If L is nonzero, its product span has dimension at least dim L+127. To see this take a basis with distinct leading exponents in one variable, then multiply the largest by monomials giving each of 127 larger exponents, in addition to keeping all original leading exponents. Hence dim L≤128−d. Pivoting costs at least d bits. If L is zero, the affine solution set has at most one element, so this reasoning by itself gives only 2⁻¹²⁸ when d>128. Use the smaller of d and 128 bits throughout.

Alternatively take m fresh forms and any integer 1≤k≤min(d,127). The difference argument of sparse68.md gives codimension at most floor((d+k−1)/2) unless a failure occurs of probability at most

    sqrt(m·binom(127,k)·2^(−(m−1)k) + 2^(−128m)).

Indeed two failures for independent copies force the difference forms to have at least k common projective roots counting multiplicity, or to vanish identically. The correction maps cancel exactly.

## Finite calculation

Let P(n,d) bound the probability of ending above codimension 23 given n unused forms and current codimension **at most** d. One can always enlarge the current codimension to d by passing to a subspace before an estimate. Thus P(0,d)=1 for d>23, with zero price at d≤23. Take the best of ignoring one form or any indicated step of size m, success codimension d′, failure estimate p. The upper recursion for that step is

    P(n−m,d′) + p·P(n−m,d).

The choice is made from n,d only. Conditioning on the used forms leaves the remaining forms fresh. The checker rounds all prices up in units 2⁻²⁵⁶ and uses dyadic upper estimates for the square roots. The result P(58,255)<2⁻¹⁶² suffices with the grid density, the earlier B₀ price and both signs across 4096 proposals.
