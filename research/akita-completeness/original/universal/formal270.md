# At least 270 formal coordinates in one B₀ slice

For every fixed nonzero native table, choose the same maximum-rank slice as in [initial](initial.md). Outside setup probability below **2⁻³⁸¹**, its **formal** B₀ product has scalar rank at least 270 through T=T₀. This makes no lift or support assumption. The reduced rank 256 of initial.md can be used on the same slice by adding its own exception. Run [formal270.py](formal270.py).

## Many high Hankel ranks in a large space of functionals

For length-n polynomials use L=2n−2, with base field size q prime and q>L. Regard a functional λ on formal outputs as acting on homogeneous binary forms of degree L. Its Hankel matrix in degree n−1 represents the bilinear form (u,v) ↦ λ(uv). In any m-dimensional linear space of these functionals, m≤n, the proportion with Hankel rank below m is ≤m/q.

Indeed map λ to the polynomial fλ(t)=λ((X+tY)ᴸ). This is injective because the binomial coefficients are nonzero. Take a basis giving distinct polynomial degrees dᵢ by elimination. The Wronskian with derivative orders 0 through m−1 is nonzero. Its coefficient at degree Σ dᵢ−m(m−1)/2 is the product of leading coefficients times the Vandermonde determinant in those degrees, by the monic falling factorials. The degrees are distinct modulo q. Over the rational function field in t one can therefore find a linear combination of the basis functionals vanishing on

    (X+tY)^(L−i) Yⁱ,    i=0,…,m−2,

and nonzero at i=m−1, using the derivatives and q>L. In the basis X+tY,Y this gives an invertible m-square Hankel corner by the first nonzero anti-diagonal. Thus some m-square minor in the original basis is a nonzero polynomial of degree m in the combination coefficients. The polynomial root bound gives the claim.

## Pricing the formal annihilator

Let n=256 and m=242. Write k for the sum of the two big-sign ranks of the chosen slice and h for their sum over the native table. Then k≥2, h≤8k and the slice readings are uniform on an image of size q^(1024k). Choose at most k native rows in the slice whose readings determine it, by taking bases separately on both signs. The choices depend only on the table.

Fix λ of Hankel rank ≥m. As in initial.md, its pullback to the setup must belong to the native annihilator if λ is lost through T. This annihilator has rank at most 4k on the cheaper big sign. Record all digits on at most 4k determining big positions, costing ≤6144·4k bits. This determines the projected pullback on that sign everywhere. At a position, projection onto the big sign combines each pair of chunks separated by 1024 words. The projected pullback consists of four Hankel matrix evaluations on vectors x±ιy, where x,y are paired digit chunks of length 256 and ι²=−1. Each projected entry determines its two digits by shortness.

For each of the at most k determining native packets, its eleven slots contain 44 such pairs. After recording at most n−m additional projected input entries per pair by elimination, the whole packet's digits are known. Each entry costs at most six bits. These packets determine all slice readings. Hence at fixed λ the count of possible slice readings is at most

    2^((4·6144+88·3·14)k) = 2^(28272k).

If formal rank is below 270, the annihilator has dimension at least 511−269=242. Apply the first paragraph on any m-dimensional subspace in it. At least (1−m/q)qᵐ functionals of rank ≥m are lost. Sum the count over at most q⁵¹¹ functionals and divide by this multiplicity and by q^(1024k). The price is less than 2⁻³⁸¹ even at k=2. No other products are held when measuring this rank.
