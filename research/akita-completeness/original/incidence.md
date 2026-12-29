# A two-circle count for the signed 31-subsets

For the uniform signed 31-subset of 128 positions put ζ = exp(iπ/128), R = 13,
ε = 351/2^48 < 1.25·10⁻¹². The calculation gives

    P(R−ε ≤ |Σ cⱼ ζʲ| ≤ R) < 5.697·10⁻⁶.

[Incidence.annulus128](ShellAnnulus.lean) proves `AkitaFilter.AnnulusOne 128` without premises. [The original sampler transfer](PoolTransfer.lean) uses this theorem. The Lean calculation counts 575,360 signed four-subsets in 8,990 rotation classes. It checks the [generated tables](shell_tables.py) for separation, radial and inverse-radius bounds, then sums [the band charges](ShellBand.lean). The sharper numerical value above belongs to the independent calculation below.

The finite rational checks are in [incidence.py](incidence.py) and use only the integers of [Roots.lean](Roots.lean).
Their only trigonometric input is the bound of one table unit in [Stock.cosTable_error](RootTable.lean).
The count concerns the full uniform shell before any filtering. Run
`python3 -I -B incidence.py` in this directory.

## Splitting a support

Condition on the four numbers of positions in the residue classes modulo 4.
Each class has 32 positions and is independently uniform at its given weight, signs included.
Up to rotation, its directions are the first 32 powers of η = exp(iπ/32), with both signs.
Let a be the largest count, breaking ties by class index. Charge a ≥ 21 at full probability.
Otherwise choose another class with smallest count b ≥ 4, again breaking ties by class index.
Such a count exists because 31−a ≥ 11. Write h = b−4, y = min(a,14).

In the b-class expose h signed positions uniformly and let X be the sum on 4 fresh signed
positions in its remaining 32−h slots. In the a-class expose a−y signed positions uniformly
and let Y be the sum on y fresh signed positions in its remaining 32−a+y slots.
Expose the other classes as well. Write Z for the sum already exposed, W = Z+Y.
This generates the intended uniform law since every support has equally many choices
of the exposed part. Given the exposed data, X and Y are independent, uniform on

    L = 16 choose(32−h,4),      M = 2ʸ choose(32−a+y,y)

choices respectively. In these formulas choose(n,k) is the binomial coefficient.

At fixed four counts but averaging over all exposures,

    E|W|⁴ ≤ 2·27²,       E|W|⁶ ≤ 6·27³.

Indeed W consists of 27 signed positions sampled without replacement within each of
the four classes at fixed counts. Assign them distinct ordered labels within each class.
Expand Wᵐ conjugate(W)ᵐ for m = 2,3. Only terms with every label occurring an even
number of times survive sign averaging. When the two multisets of labels agree the
term equals one, with at most 27ᵐ m! such terms. In any other surviving term one
label occurs twice more on the left and another twice more on the right. All remaining
factors cancel. In different classes the mean vanishes by independence and the sum
of the 32 squared directions being zero. In the same class the mean is −1/31 by
sampling two distinct positions from those squared directions.

## Weighted second moment

For fixed exposures and Y let D count the X choices with R−ε ≤ |W+X| ≤ R.
An occupied row has |W| ≥ R−ε−4 > 8.99. Use

    D ≤ 1_{D>0} + √(D(D−1)).

Markov for the first term and Cauchy–Schwarz with |W|³ for the second give

    E[D/L] ≤ 2·27²/(8.99⁴ L) + √V,
    V = 6·27³ E[D(D−1)/(L² |W|⁶)],

with the integrand defined to be zero at W = 0. Thus one must count ordered distinct
X choices at the same Y. The moment bound here is averaged over the exposures.
No tail estimate conditional on fixed exposed signs is used.

## Counting Y choices

Choose an even e > 2y and let δ be a positive lower approximation to
(16(e−2)/15)^(−15/2). Any set of Y values of diameter strictly less than δ
comes from at most K = floor(e/(e−2y)) choices.

To see this, the difference between two distinct signed choices, after removing the
class rotation, is g(η), with g a nonzero integer polynomial of degree at most 31.
The polynomial X³²+1 is irreducible by Eisenstein at 2 after translation by one.
The product over the 32 odd powers of η of the evaluations of g is a nonzero
integer, for instance the determinant of multiplication by g in ℤ[X]/(X³²+1).
The roots come in conjugate pairs. For one from each pair, the product of the 16
squared moduli is at least one and their sum is 16 times the squared coefficient
distance, by geometric summation. That distance is an even integer since each
coefficient vector has squared length y. If it were at most e−2, AM–GM on the
other 15 squared moduli would give |g(η)| ≥ δ. Thus the code of choices in one
such set has squared distances at least e. For m choices the sum of the squared
distances over unordered pairs is m²y minus the squared norm of their sum, at
most m²y. Hence m(m−1)e/2 ≤ m²y, as claimed.

Take distinct X values x,x′ with d = |x−x′|. The finite verification below gives
d ≥ 7·10⁻⁶. Also d ≤ 8. In coordinates centered at −(x+x′)/2 with first axis
parallel to x−x′, write W as (u,v) relative to that center. Both squared distances

    (u ± d/2)² + v²

must be in [(R−ε)²,R²], an interval of length less than 3.25·10⁻¹¹. Thus
|u| ≤ 1.625·10⁻¹¹/d. Averaging the two squared distances shows

    v² ≥ (R−ε)² − 16 − (1.625·10⁻¹¹/(7·10⁻⁶))² > 12.3².

On either sign of v the variation of v is bounded by
(3.25·10⁻¹¹ + (1.625·10⁻¹¹/(7·10⁻⁶))²)/24.6 < 2·10⁻¹².
Split the u interval, on each sign separately, into at most 1+λ/d pieces
of length ≤ δ−2·10⁻¹², where

    λ = 3.3·10⁻¹¹/(δ−2·10⁻¹²).

Each piece has diameter strictly less than δ by the triangle inequality.
Translation by Z preserves diameter, so at most K choices of Y occur there.
On one sign of v the perpendicular component of the center has the same
weak sign as v, hence |W| ≥ 12.3 on that sign. On the other sign use
|W| ≥ 12.9999−min(|x|,|x′|). Put

    F(r) = 6·27³ [(12.9999−r)⁻⁶ + 12.3⁻⁶].

At fixed exposures the ordered pair contributes at most
(K/M)(1+λ/d) min(F(|x|),F(|x′|)) before averaging over pairs with denominator L².
For the constant term use only F(|x|). Averaging over exposures, x is uniform
among the N₀ = 575360 unrestricted 4-position choices. For the inverse-distance
term the probability of any ordered pair is at most 1/(N₀ L), since after
selecting x and the exposures the chance of any x′ is at most 1/L. These
comparisons are valid after counting Y because the displayed bound is independent
of the exposed data. The finite estimates below therefore give

    V ≤ (K/M) [0.103 + λ (N₀/L) 0.20].                                  (1)

## Finite four-position calculation

In this paragraph x and x′ are independent uniform choices on all N₀ choices
in one class after removal of the class rotation. We check

    E F(|x|) ≤ 0.103,    E [F(|x|)/|x|] ≤ 0.071,
    E [1_{x≠x′} min(F(|x|),F(|x′|))/|x−x′|] < 0.20.

Identify a choice with a 4-subset of ℤ/64 containing no antipodes. Rotations act
freely since a nontrivial subgroup contains the half-turn. There are N = N₀/64 =
8990 orbits. List the representatives containing zero that are lexicographically
first among the four shifts containing zero. Rotate each once more to have
largest computed real coordinate. Only the verified inequalities on the resulting
coordinates matter, so resolving an exact angular tie is unnecessary.

Write S = 2⁴⁸. For each rotated representative let (A,B) be the sum of the table
pairs at indices 4j and 64−4j modulo 256. After division by S each coordinate
has error ≤ 4/S. For m = floor(√(A²+B²)), the radius lies between (m−6)/S
and (m+7)/S. The script checks radius ≥ 0.019 and 1000(|B|+4) ≤ 50(A−4).
Thus the real part is positive and the unit direction has distance ≤ 0.051
from 1, since for t = |Im x|/Re x one has 2−2/√(1+t²) ≤ t².
The script uses the radius upper bound in F and the lower bound in 1/r,
rounding each ratio upwards. This proves the first two bounds.

Fix the first representative and apply a uniform relative rotation ηᵏ to the
second one. For 2 ≤ k ≤ 62 the distance between their unit directions is
at least sₖ = |1−ηᵏ|−0.102. All lower estimates on sₖ exceed 0.09.
For radii r,r′ and unit directions p,p′ the squared distance is
(r−r′)² + rr′ |p−p′|².
Consequently the weighted inverse distance is bounded by

    [F(r)/r + F(r′)/r′] / (2 sₖ).

Indeed 1/√(rr′) ≤ (1/r+1/r′)/2. The script checks Σ 1/sₖ divided by 64
is at most 1.39 using the table at 4k and 64−4k, subtracting two integer
units from the computed chord length before rescaling. The contribution of
these rotations is at most 1.39·0.071.

For relative rotations 0,1,−1 use square grids of side 2⁻ᵐ for
m = 2,3,5,7,10,13,17. The cell indices are the floors of the computed
coordinates times 2ᵐ/S. If two true points have distance below
2⁻ᵐ/1.0001 then each index differs by at most one, since 8/S <
(1−1/1.0001)2⁻¹⁷. Count all ordered pairs in neighboring or identical cells,
subtracting the one identical choice per first representative. The counts are

    53659676, 20901245, 1650258, 103455, 3736, 349, 0.

In particular the final separation exceeds 7·10⁻⁶ on distinct choices.
For distances at least the first cutoff charge 1.0001·4 times the mean F,
times 3/64. For each consecutive pair of exponents m,m′, charge its
earlier grid count divided by 64N², multiplied by 1.0001·2ᵐ′·0.257,
since F(4) ≤ 0.257. This gives less than 0.094 for the three rotations,
and together less than 0.20 for all rotations.

## Combining the counts

For each count profile with a ≤ 20, minimize (1) over even e from 2y+2 to 32.
The script floors δ at 16 decimal places using integer square root, checking
δ > 2·10⁻¹². It rounds √V upwards at 15 decimal places. Average the resulting
bound, including the diagonal term and the exceptional profiles, with weight
∏ choose(32,aᵢ) / choose(128,31). The exact rational upper bound is below
5.697·10⁻⁶. This is sufficient for the existing one-frequency reduction.
