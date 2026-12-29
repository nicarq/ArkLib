# One specified donor with a restricted mask

Use the notation and conditional moment of plainprice.md. This is a sufficient result for V₀=958 and the following exterior statistics. Assume a≤970, λ≤23.5, ‖H‖op≤3.05, tr H≤229 and ‖H‖²_F≤158, with P an orthonormal plane invariant under the four-site shift. Specify one mask row r before exposing any masks. On that row require the diagonal of PPᵀ in [.00188,.00223] and the trace of the principal block Hᵣᵣ at most .67. By the signed shift, ‖Hᵣᵣ‖op≤.335. These are hypotheses. The selected free-row example with two donors and marked row 7 in marked.cpp satisfied them on the 24 iid files of fewplane.md. The last four numbers per group give the restricted trace, maximum restricted diagonal of H, minimum and maximum projector diagonals in the row.

## Fixed support, fresh signs

Hold any particular support S of 31 sites in this one row, leaving the original fair signs and every other prospective mask fresh. The following are total log moment prices including t(a−958). The first row applies to every support. Additional rows give an optional improvement for the score v below. Require the two plainprice.md tests in the rescaled representation below, at total conditional cost less than exp(−108). They need not be the same tests as in an unconditional application. If using different tests on disjoint support classes, take the indicated test on each class. If intersecting multiple tests, charge each failure.

| v at most | .077 | .086 | .092 | .098 | .105 |
|---:|---:|---:|---:|---:|---:|
| all | 15.99 | 30.81 | 41.05 | 51.28 | 63.23 |
| 29 | 15.48 | 30.14 | 40.33 | 50.52 | 62.41 |
| 26 | 13.06 | 26.59 | 36.51 | 46.45 | 58.05 |
| 23 | 11.21 | 23.01 | 32.63 | 42.32 | 53.62 |
| 20 | 9.97 | 19.58 | 28.82 | 38.25 | 49.26 |
| 18 | 9.40 | 17.41 | 26.29 | 35.53 | 46.36 |
| 16 | 8.95 | 15.36 | 23.73 | 32.76 | 43.39 |

Multiply the exponential of this price by the prospective support class probability. Any extra sign tests may be dropped after their uses. For a class chosen using signs, use the probability of its support projection or the signed estimate below. No law conditional on acceptance is implicit.

Write s=.2326, d=1/s−1, c=.00223, h=.335 and f=3.05. Put R diagonal, equal to one outside row r, 1/√s on S and zero on its complement in that row. Express x=R y using √s times each marked sign on S and zeros elsewhere on r. Every scalar proxy in plainprice.md has p≥s, so the same linear estimate applies to y. Indeed each marked coordinate costs at most s times the squared argument divided by two. The other eleven rows use the original proxy with at most its full nonnegative normalization. The same conclusion holds for the zero-cost proxy β.

In each class i mod four the entries of P z for a unit direction z are √pᵢ times cosines with step an odd multiple of π/32 and pᵢ the projector diagonal on the class. Let uᵢ bound the sum of their squared cosines selected in S, uniformly over the initial phase. For kᵢ selected sites one can use

    uᵢ=kᵢ/2+|∑ exp(2iθⱼ)|/2 ≤ kᵢ/2+sin(kᵢπ/32)/(2 sin(π/32)).

The sum is over those sites, θⱼ their actual angles and i in the exponent denotes the imaginary unit. The inequality follows by projecting the 32nd roots in the direction of the sum and taking the kᵢ largest projections, a contiguous arc. Define

    v=∑ᵢ [uᵢ+.16(16s−uᵢ)₊].

The code uses a degree-five sine upper bound on the reflected argument, a cubic denominator lower bound, and also the trivial bound uᵢ≤kᵢ. Enumeration of the partitions of 31 gives v≤29.56250, with the unrounded rational ceiling used for the first row. Since pᵢ≥.84c, every direction satisfies

    ‖RPz‖² ≤ 1+c(v/s−64),   ‖(R²−I)Pz‖² ≤ c(64+(d²−1)v).

Indeed the first increase sums pᵢ(uᵢ/s−16), with a lower bound on pᵢ needed at negative coefficients. The second uses the full mass of row r plus d²−1 times the selected mass.

Write H=VVᵀ with PᵀV=0. Dominate the shifted quadratic by R C₊ R. Its nonzero spectrum equals that of the Gram of the column blocks √λ RP and RV. Put

    A=23.5(1+c(v/s−64)),     g=f+dh,     e=c(64+(d²−1)v).

The two diagonal blocks have norms at most A and g. The squared norm of the cross block is at most 23.5 h e by inserting R²−I between Pᵀ and V. Thus the leading eigenvalue is at most A+23.5 h e/(A−g) by the two-by-two eigenvalue formula. Replace the two largest eigenvalues by this ceiling. The rest are bounded in order by the eigenvalues of VᵀR²V by interlacing. This last matrix is at most VᵀV+d VᵣᵀVᵣ. Hence the remaining trace and squared Frobenius ceilings are

    229+2dh,    158+4dfh+2d²h².

The norm g is below 5. Apply plainprice.md with cutoff 5. The resulting leading ceiling is rounded up to hundredths in marked.py.

## Fully fixed signs on the marked row

Now keep the entire signed row e, extended by zero to the other rows. Put u=‖Pᵀe‖². Without either projection test, the log prices below apply at the indicated t.

| u at most | .077 | .086 |
|---:|---:|---:|
| 0 | 8.38 | 10.13 |
| .1 | 9.72 | 14.03 |
| .25 | 11.53 | 19.19 |
| .5 | 14.47 | 27.57 |
| 1 | 20.25 | 44.05 |
| 1.5 | 25.99 | 60.37 |
| all | 32.21 | 78.02 |

Indeed u≤31cv by Cauchy. Take W=[√λ P,V], J the coordinate projector outside row r, and m=2βt. Gaussian linearization using the proxy only on the remaining rows gives, above the shift,

    −log det(I−mWᵀJW)/2 + t eᵀW(I−mWᵀJW)⁻¹Wᵀe.

The second diagonal block of the matrix inverted is at least qI with q=1−mf. The first diagonal block is at least (1−mλ(1−64·.00188))I by the row mass of each direction. The cross block has norm at most m√(λω) where ω=64ch, since PᵀV=0. Its Schur complement in the first block therefore has lower bound

    b=1−m·23.5(1−64·.00188)−m²·23.5ω/q>0.

Use the determinant estimate on the second block from plainprice.md with cutoff 5, and −log b for the Schur complement. By block square completion, using ‖Vᵀe‖²≤31h, the remaining term is at most

    t·31h/q + (t·23.5/b)(√u + m√(31hω)/q)².

This proves the table. Multiply the resulting exponential by the marked signed-row class probability. If events also use other rows the priced class must contain their projection to the marked row. Alternatively for any class of prospective mass p and any stronger-tilt bound M on the required indicator, Hölder at t<t′ gives log cost at most (t/t′)M+(1−t/t′)log p when the same centered statistic is used. Keep any further opening surcharge separately. Run PYTHONPATH=../l3 python3 -B marked.py.
