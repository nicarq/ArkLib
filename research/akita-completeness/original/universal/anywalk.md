# Universal convex order for the low two digits of the first response

Fix any setup and root response on the actual honest fp32 path. Expose the supports of all 110 L1 prospective masks. No rank or support hypothesis is used. The signs are still independent. For the integer response z at any one logical site put

    l(z)=(z+8) mod 16 − 8,
    m(z)=(floor((z+8)/16)+8) mod 16 − 8,
    F(z)=l(z)²+m(z)².

Let B be uniform on the 32 multiples of eight modulo 256. For every increasing convex g on [0,128],

    E g(F(z)) ≤ E g(F(B)).

In particular the conditional mean is at most 53.5. This is a stronger law than Jensen with the alphabet maximum 128. It also works if some columns are zero. No independence across sites is needed. For arbitrary nonnegative weights p summing to one, the same conclusion holds for Σ pᵢ F(zᵢ) by Jensen, including pᵢ=wᵢ/917504 with wᵢ the pack weights from original/StockSource.lean. The weights can depend on everything before the fresh signs. On actual passing paths the displayed integer digits agree with the response digits by Stock.admits. To use this with a first-passing proposal and a nonnegative increasing convex test, drop the passing indicator and use the factor 1.000000002 from carry/argument.md once. This removes the need for native rank or repeated blocks from the **low and middle energy prior** of earlytrace.md and generaltrace.md, albeit with a different price at larger slopes. It does not assert a joint digit grid or pay for a whole L3 admission by itself.

## Reduction to a finite bound

At any one site z is a sum of independent Rademacher signs with at most 110·31 coefficients, each in [−4,4]∩ℤ. Indeed expansion and the negacyclic product read one input coefficient per selected tap and row, including its possible wrap sign. All X₁ words obey this alphabet by Stock.foldParts including the binary words. Write nₐ for the number of steps of absolute size a=1,2,3,4, and S=Σ a² nₐ. The law is symmetric even if the support is biased. It suffices to check the hinge functions K(z)=(F(z)−k)₊ for every distinct k in the finite range of F except the largest. The piecewise linear interpolant of g on that range is a constant plus a nonnegative combination of those hinges.

When S<16 we have |z|≤15, F≤65 and F(z)≤z²+1. Thus E K≤16(65−k)₊/65. Otherwise use integer bins [n,m] covering [16,54560]. On each bin apply the cheaper of the following two estimates to each hinge.

* For 1≤j≤8 the event |m(z)|≥j implies |z|≥16j−8. With x=(16j−8)²/(2m), bound this probability by the minimum of 1, 1/(2x), 2/(2+(2x−1)₊²) and 2 exp(−x). These follow from the second moment, one-sided Chebyshev on z² with Var(z²)≤2S², and the Gaussian proxy S. Sum by parts against (64+j²−k)₊, including the term at j=0.
* For h from 0 through 128 let cₐₕ=cos(πah/128) and let bₕ denote the real Fourier coefficient of K at h, doubled except at 0,128. Then E K=Σ bₕ ∏ cₐₕ to the respective powers nₐ. Only the real coefficient occurs by symmetry. Enumerate all sixteen parity patterns. Include the sign of the product in bₕ and set the resulting coefficient to zero if an odd count has a zero cosine. When a zero occurs with even positive count, the actual term is zero and the following absolute-product bounds still apply. For magnitude Pₕ=∏ |cₐₕ|^nₐ we have

        minₐ |cₐₕ|^(m/a²) ≤ Pₕ ≤ Σₐ (nₐ a²/S) |cₐₕ|^(n/a²).

    The upper estimate is weighted arithmetic-geometric mean, the lower the minimum of the factors before weighted averaging. Use the lower expression on negative coefficients and the upper on positive ones. Sum the latter over h **before** replacing the weighted average over a by a maximum.

Run python3 anywalk.py with the path to original as sole argument, using its Roots.lean certified cosine table with unit error on scale 2⁴⁸. The checker rounds Fourier coefficients upward after applying the sign and bounds the fractional powers via integer a²-th roots on scale 2⁸⁰ followed by outward integer powering. It checks every bound against the exact uniform average on the 32 multiples. The exponential in the first bound uses 40 nonnegative Taylor terms for its reciprocal denominator.

Replication from original/universal uses `python3 -B anywalk.py ..`. The script reads only ../Roots.lean besides the standard library. The bins cover the entire range because the next left endpoint is one after the previous right endpoint. The Fourier calculation needs only the table's absolute error, not equality with a floating approximation. After multiplication by a proposed sign, add the total hinge weight in table units to cover coefficient error. If the product is identically zero because of an odd count of zero cosines, the same nonnegative allowance covers zero. The resulting positive and negative terms can be bounded in opposite directions, including any other case where a cosine vanishes. These are written arithmetic checks for the prescribed mask law.
