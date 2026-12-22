# A signed polynomial for the part above the center

The calculation in this note acts before L2 selection. All statements on retained prefixes include the real setup and earlier stops. Extend both raw sides across L2 failures by ordinary convolution and balanced residues. The upper bound on a failure is automatic since the target positive part is zero.

On a matched side, let X denote twice the centered low energy with its parity contribution removed. Let C denote twice the weighted sum of the first one or two carried harmonics at the matched address, as in mixed.md. Write O for the ordinary opening less 4816 on a retained nonzero ordinary opening. Set it to zero on an absent or structurally zero opening. The latter substitution increases the total in that case. The point giving O is independent of the raw masks at fixed prefix. For any nonnegative c the polynomial
~~~
 P(t) = t⁶ + (850/1331) c t² (t−6c/5)² (t+23c/34)
~~~
majorizes (t₊)⁶. This is immediate for t≥0. For u≥0 use
~~~
 P(−u) = (u−c)² u² (u² + (1812/1331) c u + (828/1331) c²).
~~~
PooledCost.PositiveSixth.majorant proves the rational inequality. Its application here uses rational approximations to any real arguments by continuity, or the same polynomial identity over the reals. The reference X* uses independent uniform balanced digits, with the identical parity subtraction. Put
~~~
 Q(y) = E_* P(X*+y),     Q_j = sum_{i≥j} binom(i,j) P_i E_* (X*)^(i−j).
~~~
The coefficients Q_j are nonnegative for every retained choice of c, checked by exact arithmetic. This check makes it possible to use the signed upper bounds for C despite negative original polynomial coefficients.

## Opening powers

Use pooledcost/sixth/README.md § Mean bounds on arbitrary events for the first four moments. With N=157353 the upper bounds on the absolute values of these signed moments are .001, N, 4300000 and 3N². The third moment is nonnegative. A nonzero opening has second moment at least 157351 on the projection test. Indeed the independent grid second moment is 157352. Using 198·42.5^j/q for the scalar moment errors, the same product calculation as in pairedlanes/pricing.md gives an absolute error below one after adding the projection error 9(224·1200)²/q⁴. In that calculation the single-site mean error enters the off-diagonal terms quadratically, because the corresponding reference means vanish.

Consequently with V=3N²−2N·157351+N²,
~~~
 |E O⁵| ≤ 9520 V + 2N·4300000 + .001 N²,
  E O⁶  ≤ 9520² V + 6N³.
~~~
For a tested nonzero opening use E(O²−N)²≤V. Multiply its integrand by O or O², pay the corresponding deterministic cap and expand. On a replaced zero opening both powers vanish, so the resulting upper bounds remain valid. This step uses only four-coordinate projections. Write M_j for the resulting absolute bounds, with M_0=1.

## Averaging the polynomial

Normalize the weights c_i of prices.md on the 1024 matched sides. Let f be the total fraction of the ordinary ones. For any event of original mass p let y_j be the event mean bounds of the nonnegative envelopes for the signed moments of C from phases.md. Let o_j be the corresponding bounds with normalized ordinary weights only. Use y₀=o₀=1. Let e_j be the upper means of the total absolute errors for replacing X by X* in (X+C)^j from mixed.md. These errors are averaged with all-side weights, and e₀=0.

At each fixed retained prefix first integrate O. The coefficient of (X+C)^j has magnitude at most
~~~
 g_j = sum_{i≥j} |P_i| binom(i,j) M_(i−j).
~~~
Consequently the event contribution of the replacement errors is bounded by sum g_j e_j. The remaining expression contains the independent reference, and is exactly E Q(C+O). The following is an upper bound including the errors.
~~~
 sum_j Q_j y_j + sum_j g_j e_j
   + f sum_{m=1}^6 M_m sum_{j=0}^{6−m} Q_(j+m) binom(j+m,m) z_(m,j).
~~~
Here z_(m,j)=o_j except when m∈{1,5} and j odd, where it is the upper square root of o_(j−1)o_(j+1). This last step is Cauchy on the entire event, after taking absolute values at the opening orders whose signs are unknown. For m=2,3,4,6 the conditional opening moment is nonnegative. Multiply its bound by the nonnegative upper envelope on each prefix, even when the true signed C moment is negative. No factorization of C and O across the selected prefixes is used.

Take the positive sixth root, then add the sixth norms of the removed low parity and carried remainder by the triangle inequality. This uses (x+y)₊≤x₊+|y|. When the analogous calculation uses the full centered low energy, omit the parity addition. Minimize over the verified polynomial and harmonic choices separately at each mass.
