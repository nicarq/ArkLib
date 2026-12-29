# Conditional high tails for the L2 openings from nearest field frequencies

Assume precisely the pre-point comparison and constant-character tests in ojoin.md. Fix any request and returned proposal meeting weak lift. Include these tests in its predetermined list of size ≤2³⁷. At a retained history, conditional on all data before the independent L2 point, choose a single L2 opening cell j<96 or 112≤j<240. Write l=j mod 8. These are lower bounds on −log₂ Pr(oⱼ≥v), in addition to ojoin. A zero in the table gives only the trivial probability bound.

    v     9000 9500 10000 10500 11000 11500 12000 12500 13000 13500 14000
    l=0      0    6    12    20    29    38    47    57    68    78    89
    l=2     23   31    39    48    56    65    74    82    91   100   108
    l=3…7   29   37    45    54    62    70    78    87    95   103   112

Use the better of all available bounds at the threshold. Plane 1 retains only ojoin. A row identically zero in the exceptional earlier case has zero cost for every positive threshold. No conditional estimate is claimed for 12 and 13 apart from the affine-span alternative of ojoin. These comparisons allow multiplication by any pre-point indicator, including a joint grade and radius event. To price some j, sum over all relevant j. No independence between the cells is needed.

## A digit test of Fourier norm at most one

Write q=2³²−99, r=16^l, P=16r, m the nearest integer to q/P. Use the signed representative y in Stock.representative. For radix 16 and eight planes the positive cut satisfies

    7 Σ_{h=0}^7 16^h = 2004318071 < (q−1)/2.

Thus |y| need not be ≤q/2. First center the angular approximation at the midpoint y₀ of the interval of q representatives. Put a=8(r−1)/15. Iterated radix decomposition gives d_l(y)≡floor((y+a)/r) mod 16, with d_l in [−8,7]. Consequently

    y/r ≡ d_l(y) + ((r−1)/2−a)/r + e     (mod 16),
    |e|≤(r−1)/(2r).

Define θ(y) modulo 2π by

    θ(y)=(π/8)·[16 m(y−y₀)/q + y₀/r − ((r−1)/2−a)/r − 8].

Changing the representative by q does not change the angle. The angular distance to zero is at most π/8 times min(8,8−|d_l(y)|+δ), with δ=(r−1)/(2r)+8|mP−q|/P. This uses |y−y₀|≤q/2 throughout.

Set G(x)=Σ_{h=1}³ bₕ(1−cos hx) for bₕ≥0. The script checks monotonicity on [0,π] using G'(x)/sin(x)=b₁+4b₂ cos x+3b₃(4cos² x−1). Choose cap C so

    d²+G(π min(8,8−d+δ)/8) ≤ C,     d=0,…,8.

This bound uses 355/113 for an upper π when the argument is strictly below π, with the endpoints evaluated at π exactly. For the interior cases the enlarged argument remains below π. The cosine lower bounds are Taylor polynomials of degree 64 with the absolute Lagrange remainder subtracted. This proves d_l(y)²≤C−G(θ(y)).

Use the physical opening field words of ojoin and the packing weights w=1 on 32 of them and w=2 on 96. For s>0 choose the test

    F=∏ exp(−s w G(θ(y))).

Each factor has Fourier absolute sum at most one. Expand the exponential of the cosine sum and use that each shifted cosine has Fourier absolute sum one. This argument applies directly on the finite prime field since m is integral. Thus ojoin gives E_point F≤E_grid F+10/q⁴ on its retained history, without multiplying the error by a growing norm.

For the independent uniform field mean let M(t)=E exp(−t G(θ(y))). Set x=tΣb and T(z)=Σ bₕ(z^h+z^(−h))/2. For t=s or 2s the checks have 0<x≤2. The powers through 40 of T contain no harmonic beyond 120. Since m is prime to q and 120<q, averaging over y leaves precisely their constant terms independent of the angular translation. The remaining exponential terms have absolute sum ≤2x⁴¹/41!. Hence

    M(t) ≤ [Σ_{h=0}^{40} t^h CT(T^h)/h! + 2x⁴¹/41!] / [Σ_{h=0}^{40} x^h/h!].

On oⱼ≥v the test F is at least exp(−s(224 C−v)). Thus the desired probability is at most

    exp(s(224 C−v)) [M(s)^32 M(2s)^96 + 10/q⁴].

Run python3 -B otrig.py. It tests s=19/2000,…,31/2000 at half-integer b chosen in the script. The exponential upper bound uses the Taylor series through degree twenty at 1/1024 of its argument with twice the next term added, and raises the upward-rounded result to the 1024th power. All displayed bounds use rational arithmetic.

## Simultaneous thresholds with N₊

Run otrigcut.py with the regenerated nactual files of ngrade. The rows give b,n followed by four integers t₀,t₁,t₂,t₃. For the N₊ geometry and k<512 put j=(3k+2) mod 512. For j<96 or 112≤j<240 set i=min(j mod 8,3). On each corresponding preceding mask grade b enforce

    Nₖ>n  implies  oⱼ<tᵢ.

For example at b=0 the output gives

    n         t₀      t₁      t₂      t₃
    18000   14000   14337   12500   12500
    20000   13000   14337   11500   11500
    22000   11000   12000   10500   10500
    25000    7500    7500    7500    7500

The threshold 14337 is automatic. The charge of all other exclusions together is below 2⁻¹⁵¹ on the normalized true prior of ngrade, before the usual outside factors. In fact fix one of the 13 preceding thresholds, one of 15 radii and one of the four plane categories. Apply the conditional estimate of this file or ojoin to each relevant k after fixing the actual earlier observations and prospective proposal before the L2 point. The pre-point indicator is measurable there. Now use ngrade on the true unweighted integral of the prior event, including its mask grade. For each side, the one-lane rule limit, evaluated on the nactual individual-pair tail table selected by merge, upper bounds this one-k prior mass after multiplication by the side's d_s. Add over all relevant k and both sides, with **no** cap at one on the sum. In the checker count(b)[n][i] is this sum in units 2^(−192−b). Thus the selected t ensures the total cost of this category is at most 2⁻¹⁶¹. Summing 13·15·4<1024 charges proves the claim. All omitted comparison masses, including the constant-character omission of ojoin and the overlap exception for ngrade, remain separate.

On the remaining event, ordinary opening majorants for j<184 can discard intervals of Nₖ inconsistent with a given oⱼ when taking the upper envelope. In the mixedpair integration these openings do not vary with the late donors. Any resulting majorant still needs the increasing convex extension and the ordinary opening comparisons with their actual hypotheses. No independence of oⱼ between rows or of two different N values is asserted. The checker treats j up through 239 for the joint probability alone.
