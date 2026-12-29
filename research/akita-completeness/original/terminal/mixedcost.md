# Mixed rows at trace price 14

Use onerow.md on the mixed design of bridge.md for m=3 or 4, including the corresponding 64-product and binary comparisons, p₃≥1/40, the T₃ comparison, external exceptions and the cut U+Δ+229712 B≤U₀. Use the actual exterior, replacing only the 64 chosen products by their packed means. In the notation of rowschur.md require

    E 1_good exp(.096(a−1090)) ≤ exp(14).

This is on the reached exterior comparison submeasure before the prospective L3 tuple and after the comparisons in onerow.md, with the usual density paid separately. The mixed trace bound is a hypothesis here. The repeated-block bound for a different choice of 64 products does not establish it.

Use the same leading plane conditions as rowschur.md, λ≤23, and require

    tr V≤89,   tr V²≤350,   λmax V≤3.9,
    ‖PᵀDP‖≤.11,   ‖DP‖≤.175.

On each designated donor row require tr Vⱼⱼ≤10, ‖Vⱼⱼ‖≤.75, tr (V²)ⱼⱼ≤37 and ‖QⱼP‖²≤.15. Then the joint mass of reaching X₄ with E₄≥25,033,103 under these conditions is below exp(−92.02) apart from external exclusions. Run mixedcost.py after rowschur.py with weightedgrid.py. The code verifies the rational negative-log bounds below. It makes no assertion about the coverage probability of the matrix or other tests.

## Weighted grid estimate

In signgrid.md use d=1 and retain the true output weight at each of the 128 frequency sites. In the sums over binary first-bit vectors v write (x,y) and (u,v₁) for the single and double pairs of masses from tilted4.py at this valuation, in its integer units. Use the pair of weights for zero and one according to the site mod four. To sum products over all vectors of cyclic rank at most k use the same halving recurrence as spectrum.py. If k≤n/2 the halves coincide, so pair (a,b),(c,d) into (ac,bd) and recurse at k. Otherwise their XOR has rank at most k−n/2 and no further restrictions apply. Use (ac+bd,ad+bc) at this smaller k. This follows by reduction of the binary polynomial modulo (X+1)^(n/2), which gives precisely the XOR. Difference consecutive enumerations for exact rank. Drop singletons at rank 128 and opposite pairs at 64 from this sum, paying them separately. The histogram estimates of signgrid.md are unchanged for each fixed frequency vector.

For opposite pairs exactly 16 pairs use two single weights and 48 use two double weights. Retain the original double upper bounds on the other 126 positions, increasing the nonzero even-frequency mass at any single position individually. Thus multiply periodic() by (3v₁²+y²)/(4v₁²). For singletons and the last two valuations the same weighted products replace the old unweighted counts directly. Denote the resulting charge by A(step,r), normalized for 512 columns. The combined threshold argument of splitprice.md works unchanged since only the nonnegative Fourier weights changed.

## Membership, prices and tilts

The respective donor counts in units of 16 columns are (14,10,8) on rows (10,7,8) for m=3, and (12,9,7,4) on (10,7,8,6) for m=4. Protect exactly one fixed 64-face per row as in bridge.md, keeping all 64 positions in the Hölder branch even when the endpoint reduces the usable face. The faces stay disjoint. Thus a row with count q has o=16q−64 ordinary columns and 64 protected columns with effective power 48. Use the following combined test at step s and rate r on each row. Its fee is

    (o A(s,r)+48 A(4s/3,r))/512,

in addition to the corresponding grid means. The exception is at most exp(−r) on the individual row mask. This tests the sum of Fourier excesses with these weights by one Markov inequality. The product bound holds after the opening split exactly as in splitprice.md.

Use the minimum signed distance δ among the designated masks. When δ≥7, class 8 requires all rows to pass the combined test at step 104 and rate 36.5, and class 7 is its complement within δ≥7. Classes 1 through 6 are δ equal to the class. The original distance arguments apply before any first-passing selection.

* In class 8 sum the combined fees on the designated rows. Drop membership only after this use.
* In classes 7 and 6 mark one row j. For class 7 its mask fails that combined test. For class 6 it has distance at most six. In either case use the class rounding bound of onerow.md. On every other row consider the combined test at rate 30 with step 84 for class 7 and 80 for class 6. If all of these pass, use that step and the grid prices for those other rows, keeping loglow only on j. Thus for each good row replace o loglow(s,d)+48 loglow(4s/3,d) in scalar() by the combined fee plus o log L(s)+48 log L(4s/3), where L is the column grid product in tworow.py. Drop the good-row tests and retain only the one marked restriction. Sum over j.
* Otherwise mark also a distinct row k failing its rate-30 test. Use step 70 and loglow throughout, with no need for the two steps to agree with those of the membership tests. Keep both marked restrictions and sum over ordered pairs. They use different independent prospective masks, so their masses multiply. This union may overcount a path.
* For classes 5 to 1 use loglow throughout and mark a row with distance at most the class. A single distance event costs at most exp(−grade(d,1)) from onerow.py.

Use the substitution in rowschur.md on the common grade. For marked grades take the row Hölder bound at the same γ independently on n=1 or 2 marked rows. Replace Qⱼ by their summed coordinate projector, h by 10n, q by 37n, α by .15n in that proof. On a single marked row keep the bound v=.75. On two rows a principal block of V need not be PSD. For clarity the determinant correction then uses the following argument. In the notation of rowschur.md let J=η Q(L−I)Q. It satisfies

    λmax J≤η x f/r,    tr J≤η(x h+x² q/r).

For two marked rows set u=1−η x f/r>0. Since L commutes with V,

    tr J² ≤ η² x² q/r².

Indeed the Frobenius norm only increases when the left projection in Q(L−I)Q is dropped, and L−I=2pt LV. For every eigenvalue z≤1−u one has −log(1−z)≤z+z²/(2u), also at negative z. The code verifies q/(2r)≤fh. Thus

    −log det(I−J) ≤ tr J + tr J²/(2u)
       ≤ η(xh+x²q/r)/u.

This justifies the same numerical charge without any positivity assumption on J. The inverse estimate uses only its upper spectral bound. The single marked row uses the PSD argument with the better of the universal and single-row bounds on λmax J.

| class | step | γ | negative log at least |
|---|---:|---:|---:|
| 8 | 104 | n/a | 93.21 |
| 7 single | 84 | .48 | 92.85 |
| 7 pair | 70 | .50 | 93.54 |
| 6 single | 80 | .54 | 97.40 |
| 6 pair | 70 | .54 | 97.90 |
| 5 | 74 | .62 | 95.66 |
| 4 | 72 | .65 | 98.50 |
| 3 | 68 | .66 | 101 |
| 2 | 64 | .70 | 105 |
| 1 | 60 | .72 | 108 |

The script removes scalar()'s original grade interpolation and substitutes these contributions, keeping its first-passing factor and the same endpoint exclusions. Round t in millions upward to a multiple of 10⁻⁷, paying 1090·10⁻⁷ because the quadratic is nonnegative. Apply the trace bound with cost 14 t/.096 by Hölder. Sum the ten upper probabilities and add the common endpoint cost and 40 exp(−108) once. The ceiling on λ may also be charged jointly with the trace as in rowschur.md.
