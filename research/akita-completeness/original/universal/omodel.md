# Larger single-cell opening tails by trigonometric majorants

Use exactly the history and excluded masses of ojoin.md. Add these tests to the list there. The following are additional negative-log₂ bounds on the conditional probability of oⱼ≥t, rounded down. Use the better of these and ojoin. In the first column d=j mod 8 is the Stock.decompose plane, with 3–7 grouped.

    d       9000   10000   11000   12000   13000   14000
    0         41      57      69      78      85      91
    1         28      47      58      67      74      80
    2         31      55      74      88      99     108
    3–7       37      61      79      91     102     110

Run omodel.py with oscores.json, ovalidate.py and ocert.py. The integer cosine coefficients in oscores.json are witness data. Their source or optimality is immaterial to the check. They were found by fitting upper bounds on a coarse phase grid while penalizing the sum of their magnitudes.

## A majorant of one squared digit

For representative y put n=16ᵈ, P=16n, N=2³²/P, and

    θ=(y+(n−1)/30)/P−1/2   mod 1.

The digit of magnitude 8−l puts θ within (n−1)/(2n·16) of either l/16 or −l/16 modulo one. Indeed the iterated balanced quotient is floor((y+8(n−1)/15)/n). Centering its width-n interval produces the shift above. Let v=(y−c)/q with c the midpoint of the representative interval, except c=0 at d=0. Set a/b=distinguished residual N−q/P modulo integers, chosen as 3/16, 99/256, 99/4096 at d=0,1,2 respectively and 99/P otherwise. Use u=θ+(a/b)v. This is an integer frequency modulo q plus a constant. For d=0 the frequency is (q+3)/16. For d≥1 it is N.

For a record m,(r,k,z) in the respective row of oscores.json define

    g(u,v)=(m+Σ z cos(2π(ru+kv)))/1000.

The domain satisfies |v|≤1/2, except at d=0 where |v|≤8/15. At d=1 there are exactly 16 offsets from each digit center. Use the entire interval of half-width .5/16 for d=2. At d≥3 no vertical frequency k occurs. Absorb (a/b)v into the shift and enlarge the half-width to .513/16 since 16·99/(2·65536)<.013. The symmetry g(−u,−v)=g(u,v) suffices for the two signs of l/16.

The check valid(i) proves g≥(8−l)² on all these ranges. Sample v with step 1/1024 and extend to 547 steps on either side at d=0. Sample the entire offset interval using 24 subintervals at d≥2 and check the exact offsets otherwise. For a smooth function on a mesh interval of length h the deviation from linear interpolation is at most h² sup |f''|/8. Apply this in each variable in turn to 1000g, bounding (2π)²/8 by five to obtain the two curvature terms of err. For sampled values floor each of the two angle contributions in turns at denominator 2¹⁸. The resulting cosine error is bounded by 4π/2¹⁸. The cosine is evaluated by reflection to [0,π] using the degree-24 Taylor sum at an angle rounded down in units 10⁻¹⁰, with 6.2831853071<2π<6.2831853072. The angle rounding and 13 rounded terms plus π²⁶/26! keep the total error below .00005. The final term of err pays for this rounding. The checked lower margins in thousandths before subtracting err are 12,10,12,18, versus errors 5,7,8,10.

## Exact moments

Let X be the sum of the 128 values 2000g−2m with weights 1 or 2 from Stock.pack. On oⱼ≥t, X≥2000t−448m. In the independent field vector term of ojoin we need moments of X to degree 36,34,46,46 by row. These can be calculated by formal Laurent polynomial convolution.

At d=0 the angles satisfy 16u=3v modulo one. Write u=3s, v=16s, possible by coprimality. The q points form a translated uniform cyclic grid in s, because both components are affine on the field and the parametrization has inverse by Bézout. Thus the frequency for one term is 3r+16k, and all total frequencies used are strictly smaller than q in magnitude. For d=1,2 the actual frequency is rN+k. In all products the total first index has magnitude below P, the second index has magnitude below N, and |rN+k|<q, so the only zero modes have both indices zero. For d≥3 only rN occurs and the same assertion holds. The encoding r+1000k in the code avoids carry into a zero mode as all total first indices are below 1000 in magnitude. Arbitrary constant phases from u,v therefore cancel on all contributing modes.

The coefficients at opposite indices are equal. Dotting the Laurent coefficients of powers j,j+1 or of j+1 with itself gives their product constant term. Binomial convolution then gives exact moments of X. The Fourier absolute sum of X is ≤W=224 times the absolute sum for one centered input, using the two opposite signed frequencies with coefficients z each. In ortho the integer recurrence produces orthogonal polynomials checked by exact inner products. For P(X)=Σ pᵢXⁱ with y=2000t−448m, require P(y)>0 and all coefficients of P(y+z) nonnegative. By ojoin.md the probability sought is at most

    (E_uniform P(X)² + 2⁻¹²⁴(Σ |pᵢ|Wⁱ)²)/P(y)²,

since 10/q⁴<2⁻¹²⁴. The script returns the best integer bit floor and a working polynomial degree.
