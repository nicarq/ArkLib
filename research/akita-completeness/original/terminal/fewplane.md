# A fixed prospective moment with one or two free rows

This note concerns the earlier exponential moment alone. It uses the matrix A in free4.md with m=1 or 2 fixed full rows among X₃[7:11] replaced by packed means, all other cells realized including the binary exterior. Put G=AᵀA/10⁶, t=.105. Condition on this exterior before the independent prospective L3 tuple x. No comparison on earlier Z₂ or O₂ is needed. The following is an upper bound on

    log Eₓ 1_D exp(t(xᵀGx−V₀))

with V₀ in millions. For example the requested test uses V₀=958 at m=2, and a possible one-row value is 1090. The same comparison with a separate opening surcharge s₀(U+C₃−u₀)₊ applies on U+C₃≤u₀. If this test is dropped one must retain and price any remaining surcharge, using an exterior upper bound when taking it outside the mask average. Indicators in D can only be removed after using their consequences. A reached first-success probability requires its own argument, such as the p₃≥1/40 comparison, and any deficient T₂ grid still needs its physical-row and binary comparison. No such rank, selection, or moment-to-admission implication is claimed here.

## Two tests

The elementary test uses any shift matrix Δ constant on each mask row. Set a=31∑ᵣ Δᵣ and B=(G−Δ)₊. Since every mask has weight 31,

    xᵀGx ≤ a+xᵀBx.

Whenever 2βt‖B‖op<1 for β=.2625 the price, without any further indicator, is

    t(a−V₀) − log det(I−2βt B)/2.

This is the prospective Gaussian comparison in ../l3/shape.md. An upper bound on the second term is −tr(B) log(1−2βtL)/(2L) for any valid positive norm ceiling L in the domain. In particular choose zero shift. If E counts the physical energy outside the m mean rows, tr G=224(E+512·56m)/10⁶, and L=tr G/2 by the signed four-site rotation. At E≤133000 for one row, or E≤104000 for two rows, the second term is less than 6.30 or 5.56 respectively.

The next test allows a larger leading plane. Choose one orthonormal conjugate plane P of the leading eigenvalue of B, where P is the matrix with two real columns. Write B=λ₀ PPᵀ+H and take λ≥λ₀. Require

    ‖H‖op≤3.05,    maxᵢ Hᵢᵢ≤.24,
    tr H, tr(H²), ∑ Hᵢᵢ² ≤ (273,194,55) for one row or (229,158,42) for two.

For every real unit y of length two require the three tests on z=P y,

    ∑ zᵢ⁴≤.00125,    maxᵢ zᵢ²≤.0024,    ∑_{i mod 128∈{126,127}} zᵢ²≤.0315.

As in dualcert.md one can use the projector diagonal pᵢ, with 3∑ pᵢ²/8 for the first expression and pᵢ in place of zᵢ² for the last two. The plane chosen must be invariant under signed shifts by four for the first formula. Require D to retain ‖Pᵀx‖²≤52. Failure costs less than exp(−108) on the prospective law, conditional on the preceding tests and charged on a bounded event. The choice of plane is fixed by the exterior. The price including the shift is at most

    t(a−V₀) + M.

| λ | M, two rows | M, one row |
|---:|---:|---:|
| 18 | 8.99 | 10.15 |
| 19 | 9.83 | 10.96 |
| 20 | 11.39 | 12.48 |
| 20.5 | 12.68 | 13.73 |
| 21 | 14.42 | 15.43 |
| 21.5 | 16.55 | 17.53 |
| 22 | 18.93 | 19.89 |
| 22.5 | 21.44 | 22.38 |
| 23 | 24.02 | 24.95 |
| 23.5 | 26.64 | 27.57 |
| 24 | 29.30 | 30.23 |
| 25 | 34.69 | 35.62 |
| 26 | 40.15 | 41.08 |

For instance with two rows the log target 16 holds whenever λ≤21 and a≤973. At λ≤23 a≤881 suffices. With the natural shifts Δᵣ=1.75 times row energy in millions, a=54.25 times the entire mean-exterior energy in millions. All prices can instead be averaged as exponentials on the original exterior law. No distributional assumption puts the exteriors into the table.

## Proof of the second test

Run PYTHONPATH=../l3 python3 -B fewplane.py after dualcert.py. We use its scalar heat estimate with a new radial cutoff. For b≥0 and a unit vector y, define

    F(b)=E exp(√b ⟨P y,x⟩+t xᵀH x).

For b≤v take an activity h in {.180,.185,…,.330}. Put w=2·.283·3.05t, p=h/(1+h), k=.00125, d=.24, c=.0024, f=3.05 and (D₀,F₂,V) the three residual ceilings above. Define

    low=max(0,p(1−(cv+6td)/40)),   high=1/(4(1−h²))+2/1230,
    q=[(high−low)²+.0315(high+low)²]/4.

The derivation of the last section of dualcert.md gives log F(b)≤R(b) with

    R(b)=F₂[−log(1−w)−w]/(2f²)+adj(h)
          +(p/2+1/1230)(b+2tD₀)
          +p(1−3p)(kb²+12tbd+12t²V)/24 +tf b q/(1−w).

The formula uses H P=0. In the fourth-order estimate ∑ Hᵢᵢ (P y)ᵢ²≤d. The same polynomial comparison applies at all the additional intermediate activities, since p≤1/4 and 15p−30p²≥1. The fixed low computed at v is a lower bound throughout each interval, which allows the same R polynomial across the interval.

For the exception use the same argument at t=0, h=.235, b=1140. If ‖Pᵀx‖²>52 some direction out of 32 equally spaced has inner product greater than .995√52, since cos(π/32)>.995. The checker verifies log 32+R(1140)−.995√(1140·52)<−108. This proof needs only the fourth-power test on P.

For the retained integral put u=4tλ. A two-dimensional standard Gaussian linearization of exp(tλ‖Pᵀx‖²) uses radius r=‖g‖²/2 with density exp(−r) and b=ur. Integrate through b=1140 in intervals of width 20. Use one activity chosen by the midpoint score with v equal to the upper endpoint. Since R is convex in b, the trapezoid bound on exp(R(b)−b/u) divided by u is valid. This is uniform over the angle.

Above b=1140 extract exp((√b−√1140)√52) using the retained indicator. Then apply the preceding heat estimate at 1140. With s=u·52/4 the tail is at most

    exp(R(1140)−√(1140·52)+s) (1+2√(πs)).

Indeed extend the integral after extracting the positive factors to all r≥0, then substitute z=√r−√s. The term 2z integrates against exp(−z²) from −√s to infinity to exp(−s), and the other term costs at most 2√(πs). This proves the table with all upper logarithms rounded up to hundredths.

## Diagnostic and the one-row benchmark

The optional exterior.cpp uses Accelerate on macOS with C++17. Pass directories holding L3_n0_input.i8 as in outside.md. It replaces rows starting at 7, prints the four sums of convolution diagonal entries for each shift mod four across all rows, the twelve physical energies and four groups of ten spectral statistics in millions. Each group is a, λ₀, residual norm, residual trace, squared Frobenius, directional fourth statistic, maximum projector diagonal, maximum residual diagonal, squared diagonal sum and two-slot projector sum. The shifts are zero, 1.5 on six response rows, the natural row shift and .7 times that shift. The output is illustrative floating arithmetic.

On the 24 iid records specified in outside.md the natural shift gave a from 964.74 to 969.94 for two rows and from 1097.44 to 1101.74 for one. The residual and direction tests held on these particular records. Leading eigenvalues were between 20.29 and 23.29 for two, and 20.14 and 23.46 for one. These are recorded exteriors with extra retained rows. They need not behave as deficient-input histories.

There is also a simple check on any proposed centering. For a fixed exterior and unrestricted prospective masks, the expectation of xᵀGx is at least 31 times the smallest of the four summed diagonal entries. This follows from independent fair signs and identical support marginals in every row. For instance on iid00-1 with one row replaced the minimum is 35.491485, so the logarithm at V₀=900 is at least .105(31·35.491485−900)>21 by Jensen. This diagnostic does not address the mass of such records, restrictions on D or the newer one-row choice V₀=1090.
