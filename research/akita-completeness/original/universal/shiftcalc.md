# Predicting a packet with coefficients chosen from earlier readings

In the setup experiment of [slotcollision.md](slotcollision.md), fix any list of earlier native packets. Let a further active packet increase native rank on at least one big sign. Test any nontrivial linear combination of its eleven digit slots over **either** big sign field. Both the coefficients and the proposed answer may be arbitrary functions of the earlier readings. Then the probability of equality is below 2⁻¹⁸⁷. The test can also abstain. This is an averaged probability over the original setup at a fixed request, before any selection depending on setup. Run [shiftcalc.py](shiftcalc.py), which imports [slotcollision.py](slotcollision.py) and compiles [shiftcalc.cpp](shiftcalc.cpp) on a machine supporting 128-bit integers.

## Conditional copies

Fix the opposite sign to one that remains free. Apply Cauchy as in slotcollision.md, replacing prediction by collision between independent copies given this sign and the earlier readings. Coefficients are shared between copies. For an index j with nonzero coefficient, the collision prescribes all still unknown digit differences in slot j after all other differences are given. The sign projection is injective on the short array of differences by the same argument as before.

Use the same grouping of slot j into runs from at most two distinct pairs of 256-word groups. For one scalar position in such a pair let x be the selected word, y the opposite word, and use primes for the second copy. Write

    δ = x′−x,    y′−y = sδ,    t = y−sx,    s = ±ι,    ι² = −1

in the field. The sign just fixed consists of the t values, up to invertible scaling. Unconditionally x,x′,y are independent uniform, independently across scalar pairs. Indeed the active packet is uniform and the free sign is uniform even given all the earlier readings and the opposite sign. Given the opposite sign, earlier readings give no further information about these two copies. We must allow the predictor to use t.

Write v,w for the two full digit difference vectors at x,y respectively. As side information give t, w, δ, all of v outside the selected run of lower digits, and the integer weighted sums for the run split after six digits if necessary. For runs of length below two ignore the entire pair by revealing everything. The predictors need only recover the remaining v. Earlier readings can be omitted once t is retained, since even randomization independent conditional on t cannot improve best guessing probability. The best guess of the joint missing data has success equal to the product of best single-pair successes, by factoring the sum of maximal joint masses over the coordinatewise side information. This argument is for each possible index j, allowing a union over j at collision level.

## Replacing t by an independent value

Write z=x+4(8¹⁰−1)/7 on the integer grid. Its ten low octal digits less four are the balanced lower digits and the top is floor(z/8¹⁰). Enlarge each of the four representatives to the grid with floor(z/8⁸) in [−92,164]. It contains the centered 32-bit grid. Let N=257·8⁸, ε=N/q−1 and η=2³²/q. Count grid quadruples satisfying the two field difference conditions at mass q⁻³ each, which dominates the original experiment on nonnegative events.

With ψ the basic additive character, put

    a_{δ,v}(k) = q⁻¹ Σ ψ(kx),    p_{δ,v} = a_{δ,v}(0),
    G_δ(k) = Σ_{v:p>0} |a_{δ,v}(k)|² / p_{δ,v}.

The first sum runs over grid pairs x,x′ of difference δ and digit differences v. The total of p over v is at most 1+3ε by Cauchy on residue multiplicities, which are one or two. At δ,v,w, omitting the uniform δ weight, the Fourier transform of the t measure is a_{δ,v}(−sk)a_{sδ,w}(k). Replace t by a uniform value preserving the δ,v,w marginal. The total variation of this change is at most

    ½ [(1+3ε)² Σ_{k≠0} E_δ G_δ(−sk) G_{sδ}(k)]^{1/2} < 23/1000.

Indeed apply Parseval on t and Cauchy with weights p_{δ,v}p_{sδ,w} over δ,v,w. The last numerical bound is justified below.

Under the replacement, w gives no advantage once δ is supplied, apart from the upper mass factor 1+3ε. The mass of x,x′ pairs outside the centered 32-bit grid is at most (1+ε)²−1. Within that grid reveal additionally both copies of each unselected lower digit. Then δ is redundant by recombination and the top difference. Thus the run price p of slotcollision.md including the top factor applies. A valid upper bound per selected pair is

    min(1, (1+3ε)[η²p + (1+ε)²−1] + 23/1000).

The checker multiplies these bounds over the selected groups, raises to the power 256, and sums over j. The result is below 2⁻³⁷⁴, as required before the square root.

## Fourier estimate

Write u=k/q, m₀=8⁸. Let D_l(u) be the average of exp(2πiau) over a=0,…,l−1. Set

    F_r(u) = Σ_{l in (r,8−r), l>0} (l/8)|D_l(u)|²,
    B(u)² = (1/8) Σ_{r=0}^7 F_r(u)².

Count repeated lengths twice. For a,b in [−92,164] with b−a=d, group the a values into classes V by the two octal digit differences at positions zero and one of b versus a. Their top difference is then determined. Set

    L_d(u) = Σ_V |Σ_{a in V} exp(2πiau)|² / (256 |V|),
    H_n(u)² = (1/256) Σ_{d in I_n} L_d(u)².

For n=−2,−1,0,1 use inclusive intervals I_n of [−256,−255], [−256,1], [0,256], [255,256] respectively. We claim

    ||G_δ(k)||_{L²(δ)} ≤ η^{3/2} M(k),
    M(k) = [∏_{j=0}^7 B(8ʲu)] Σ_n H_n(m₀u).

Represent δ in [0,q). Split pairs by lift x′−x=δ+nq and by the carries in adding the low eight digits of (δ−99n) mod m₀. Splitting a class in G can only increase the sum by weighted Cauchy. With digit plus incoming carry equal to r modulo eight, each carry choice gives an interval of length r or 8−r of possible input digits and a fixed digit difference. The low digits form a Cartesian product for a fixed path. The high difference d is fixed too. Consequently each path contributes η times the product of the eight individual terms in F for the chosen lengths, times L_d(m₀u). Translations of intervals and the fixed offset disappear in absolute value.

Bound each lift separately by extending δ to the full 32-bit grid at density η. For δ=Jm₀+δ₀ the high difference is J+256n+floor((δ₀−99n)/m₀) plus the last carry, giving exactly the stated enclosing intervals after clipping to [−256,256]. At fixed low input δ₀ take the L² norm over J by triangle, obtaining at most the sum of the low path weights times H_n. The L² norm of this sum of low path weights over δ₀ is at most the product of B. Indeed the low digits of the addend are independent uniform. Work backwards, bounding the continuation norm uniformly in the incoming carry. At a fixed current digit use triangle over the two branches, giving a factor F_r. Averaging its square over the digit gives B² for either incoming carry. This proves the claim by triangle over lifts.

Cauchy over δ and evenness now reduce the computation to

    Σ_{k=1}^{q−1} M(k) M(ιk) < 1/500.

## Integer certificate

The squared factors B²,H_n² are even trigonometric polynomials with nonnegative Fourier coefficients. The checker starts with correlations for F and for (256/257)L, rounds each coefficient down at scale A=2⁵² and computes the sums of squares by integer convolution in base 2¹⁴⁴. For each sum the number of summands is at most twice the coefficient array length and the checked bound prevents carries. Each unsquared polynomial has coefficient sum at most one by counting its inputs. For an array of length l, 8l/A therefore bounds the uniform loss per square before dividing by the common denominator. The high table divides by 256³ and rescales the roots by 257 to restore the normalization.

On each of 65536 equal intervals per period use the larger endpoint value plus the curvature allowance sup|f″|/(8·65536²), bounding 2π by 7 in derivatives. Cosines at reduced angles in [0,π] are bounded above by using a rational lower approximation of π checked via the arctangent identity and alternating series, then the degree-20 cosine upper polynomial. All roots and table products are rounded upwards. The first table bounds four successive B factors given the leading 18 fractional bits, maximizing over the intervals possible after shifts by 3,6,9 bits. The second bounds the high sum given 16 bits. Both take the maximum also with the next cyclic entry and round up at scale 2²⁰.

For a residue k, the C++ loop uses k·2²⁴+floor(99k/256), which underestimates 2⁵⁶k/q by less than 40 by expansion and k<q. Thus extracting 18,18,16 bits after shifts of 0,12,24 fractional bits misses by at most one table entry, covered by the cyclic maximum. Each table entry is at most 2²¹. The three-factor product with rounding fits in 64 bits, and shifting right six yields scale 2⁵⁴. Each pair product fits within 2¹¹⁴ and the running sum is checked after every addition against 2¹⁰⁸/1000, fitting in 128 bits. The loop covers k through (q−1)/2 and the other half follows from evenness. The remaining rational margins including η³ are checked in Python.
