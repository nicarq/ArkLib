# A fixed low test for the carried-character calculation

Use the 128 logical balanced digits behind a low L1 cell at fixed early choices, including a passing L0 proposal. Let h be a lower bound on the number of active T0 slots in the earlier column. They belong to different mask rows. For the comparison in phases.md take a fixed list of at most six nonzero carried frequencies at distinct sites. Let f be any positive integral power of its sign envelope F, as a function of these 128 logical low digits, with zero through 127 as the shift indices. The support and sign mask law at L1 is unchanged.

This note bounds
~~~
 E_U | E_raw-L1(f | U) − E_* f |  ≤  ρ δ,
 ρ=(2^32/q)^512 .
~~~
The independent reference on the right uses uniform balanced digits. The function f is fixed before the shared setup U. The early cells and earlier nonlinear suffix may enter other offsets of the response being tested. No condition on them is imposed when applying a one-slot marginal bound.

## Low output frequencies

For any nonempty lane of output-character taps, let K be its exact order, one of 2,4,8,16. Use the primitive-lane proof of pooledcost/dependent/powers.md. After reducing its eight taps to order K, the multiplicity v at one of its nonzero binary polynomial is at most seven and its index factor is d_v=2^max(0,v−1). For j≥h write U_K(j) for the independent-coset bound in that reference. For a single lane the mean over U of the absolute conditional characteristic function is at most ρ times
~~~
 B_K(h)=min(1, min_{h≤j≤max(h,14)} (64 H_K U_K(j))^(h/j)),
 H_K=1,1,2^16,2^144 respectively.
~~~
Indeed at fixed setup retain each of the h earlier masks once in the absolute conditional characteristic function. Apply Hölder over their separate marginals. In an individual marginal increase the order from h to j if useful. This uses ρ^(h/j)≤ρ. At t≥1 lanes of exact order 16 one may instead use the upper bound
~~~
 U_16(h) H_{16,t} (product of d_v over the t lanes)^(1/t),
~~~
before the common ρ. For t=1 or 2 use H_16. For larger t use the H_{16,t} of equation (3) in the cited proof, including its Cauchy interpolation at odd t. The one-slot test can use all t lanes even in the presence of lower-order lanes. The raw comparison can be minimized over any present orders before summing Fourier coefficients.

## The test has a nonnegative integer-frequency expansion

Write ψ(j) for the absolute characteristic function of a uniform balanced digit at frequency j over 128, and
~~~
 L_K(z) = sum_{u=0,…,K−1} ψ(z−128u/K),    L_K=max_z L_K(z).
~~~
Every factor exp(a(cos θ−1)) in f is the characteristic function of a symmetric difference of independent Poisson variables at argument θ, as is seen by the exponential series. Fold each auxiliary variable modulo 128. For a realization of those independent auxiliary variables, the function of the input digits is one exponential with integer frequency vector z over 128, computed by transposing the signed packed linear forms at the shifts. On reducing to the 16-point digit functions, its absolute Fourier mass for frequencies of order dividing K in one coordinate is L_K(z_i). All 128 coordinates factor. Thus an unrestricted order stratum K=2,4,8 costs at most B_K(h) L_K^128. These three estimates cover nonzero frequencies with no order-16 lane.

For exactly t lanes of order 16 take their choice in binom(16,t) ways. On the other lanes all orders divide eight. Let u=64 U_16(h) H_{16,t}. The contribution before ρ is at most
~~~
 binom(16,t) L_16^(8t) times the smaller of
   u L_8^(8(16−t))
   u + sum_{K=2,4,8} min(u,B_K(h)) L_K^(8(16−t)).
~~~
For the second option divide the remaining lanes by their largest order. The all-zero case contributes at most u after the order-16 factor is taken out. Sum these terms and the preceding three to obtain δ. The computation delta in cert/observations.py yields δ≤2^−63 at h=13, using the upper grids from middlecost/book.py. Additional active slots can be dropped.

## A sharper mask count

For the smaller support tests the following two refinements are used together. Keep the Poisson shifts independent and the original masks for every physical comparison. For even h the h-th power of the absolute real sign mean equals its signed h-th power. Expanding over h independent copies of the actual mask and then averaging the 127 independent uniform coset entries kills every term except where the h signed supports add to zero modulo K at each position. Translations of the cosets can only reduce the upper bound from counting these events. Below K=16 suffices for this refinement.

For a positive rational z assign to each independent coordinate the following weights on its h copies. At an absent entry use 1, at each possible sign use z/2. Require the signed sum to be zero modulo K. Put
~~~
 C(j) = sum_{0≤b≤j, 2b=j mod K} binom(j,b),
 Z(m,r) = sum_{i=0}^m binom(m,i) z^i C(i+r)/2^(i+r).
~~~
Given r previously selected entries in a column and m unseen ones, with their signs not exposed, Z(m,r) is the remaining mass after removing the common z^r. In the independent-coordinate law normalized by Z(h,0), every valid mask list with 31 positions in each row has the same mass. Dropping the colex restriction after fixing that size gives an upper return probability
~~~
 Z(h,0)^127 / (z^31 · 2^98)^h
      times the probability all row sizes equal 31 in the normalized law.
~~~
Here the random signs have already been paid by the factors of 1/2. Every colex support avoids position 127.

Reveal rows of zero/nonzero indicators in order. At a column with r previous selections the conditional Bernoulli parameter of the next entry is p_r=z Z(m−1,r+1)/Z(m,r). The columns are independent at this conditioning. On a path with all previous weights correct, r has mean 31(h−m)/127 across the columns. For the first row use its exact binomial probability. At each subsequent row except the last obtain a lower bound V on the mean of p_r(1−p_r) by minimizing over at most two r values giving the specified mean. This suffices by the one-constraint simplex argument. The probability of any specified next count is bounded by the constant Fourier coefficient of
~~~
 (1−2V+2V cos θ)^63.
~~~
Indeed the squared modulus of the single factor is 1−2p_r(1−p_r)(1−cos θ). Apply the arithmetic-geometric mean to 127 factors and decrease exponent 127/2 to 63 on the interval [0,1]. The integral of the absolute characteristic function bounds the desired probability. The final row is charged one. This proves estimate in cert/tilt.py. Use this upper return probability in place of U_K(h) whenever it is smaller. Nonnegativity of the coset average and the power comparison remain valid.

## Limiting how many factors each auxiliary shift can affect

For one order-16 lane split off the unit part of d_v^(1/t). The remaining mass is at most L_16^8 times
~~~
 b_t = sum_{j=2}^7 (2^((j−1)/t)−2^((j−2)/t))
                  min(1,(2^(8−j)−1)(L_8/L_16)^8).
~~~
Indeed v≥j leaves at most 2^(8−j)−1 nonzero parity strings. Each specified parity uses a translate of L_8 in each tap. The implementation uses successive upward-rounded powers in this expression. This is safe by summation by parts since the multipliers of the successive differences decrease. The unit part retains the actual product of L_16(z_i).

For any auxiliary linear frequency z_i the expectation of cos(πz_i/4) is nonnegative because the auxiliary Poisson laws have nonnegative characteristic functions. With the upper grid for ψ one has
~~~
 (L_16(z)/L_16)^12 ≤ .501 − .499 cos(πz/4)
~~~
at each residue z modulo eight. The verification read_ceiling uses the upper grid also in the denominator. The actual unnormalized numerator is no larger than its upper grid value, which is all that is needed. Each independent auxiliary shift enters at most twelve logical frequencies because there are at most six label sites and at most two logical inputs per packed read. By PooledCost.BoundedReads.holder, for any subset of the 128 factors the expectation of their product is bounded by the product of the twelfth norms. Pad with ones if the subset is smaller than twelve, and enlarge the designated readers to exactly twelve. The weights are supported on positive atoms. The upper-grid L factors are positive.

Put a=(.501)^(1/12). For a fixed choice of t order-16 lanes expand the t products of unit parts and remainder bounds. The total unit-part and remainder multiplier, after removing L_16^(8t), is at most (a^8+b_t)^t. Thus replace u by U_16(h) H_{16,t}(a^8+b_t)^t in both formulas above, and B_K(h) by B_K(h)a^(8t) for the order constraints involving those t lanes. The latter option uses just the unit-part mass, because its characteristic comparison comes from a different present lane. Keep the original K=2,4,8 contributions outside the t sum. This gives sparse in cert/tilt.py. The resulting values are at most 2^−44, 2^−63, 2^−78 respectively at h=8,10,12. At an odd h between two such even-moment calculations, Hölder on each slot followed by Cauchy on the common weighted frequency list gives the geometric mean of their bounds. This interpolation needs a comparison on that weighted list, not just a bound on the signed sum.

## Fewer nonzero labels

For m=1,…,6 distinct nonzero carried labels each auxiliary variable reaches at most 2m logical coordinates. Use the same proof with the twelfth power replaced by 2m. The constants .501 on the right of the cosine majorant become .694, .510, .502, .501, .501, .501 respectively, with the negative cosine coefficient always one minus that constant. Each of the six tables on the eight residues is checked in cert/tilt.py. The following lower bounds on the number of bits are used in cert/phases.py.

| Active slots retained | One label | Two | Three | Four | Five | Six |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 32 | 32 | 30 | 25 | 22 | 20 |
| 7 | 44 | 44 | 41 | 37 | 34 | 32 |
| 8 | 56 | 55 | 53 | 49 | 46 | 44 |
| 10 | 74 | 74 | 72 | 67 | 64 | 63 |
| 12 | 89 | 89 | 87 | 83 | 80 | 78 |

For each entry use only the indicated number of slots. Thus the calculation marked 63 uses ten even if thirteen qualify. If marked 53 use the original interpolation for nine at all label counts. For 85 use the original sixteen-slot bound. These are exponents on the absolute error of a fixed nonnegative sign-envelope test averaged over the honest setup, before including the single-slot density. The first two rows are also evaluated to expose the losses of the method at smaller supports.

## Uneven support in the four low factors

Require h≥7 in all earlier columns and, for each residue modulo 64, at least two of its four columns to have nine or more active slots. Keep every other hypothesis of the isolated test in activation.md and mixed.md, with e=1. For the high calculation use seven slots everywhere. In the phase calculation, at each address order the four low mask factors before setup so that the required counts are 7,7,9,9. The addresses of the four earlier columns differ by multiples of 64. No requirement is made on the ordering across addresses.

Write u_i for the normalized channel weights, L_i for every other retained nonnegative factor, and F_{it} for each ordered low factor at that address. At a fixed prefix Hölder gives
~~~
 sum_i u_i L_i product_t F_{it}
 ≤ product_t (sum_i u_i L_i F_{it}^4)^(1/4).
~~~
After raising to the event power s, apply the same Hölder to the reached integral. Each bracket now admits the one-low calculation of phases.md. The remaining factors, including T1 and E1, have the same powers as there. The choice of the single low block inside a channel was fixed before the setup. Therefore one may take a geometric mean of the fixed-test bounds at 7 and 9. In the final label product take this same geometric mean for each label factor. For nine slots the errors in bits for m=1 through 6 are at least 65,65,62,58,55,53 by the weighted Cauchy interpolation from eight and ten. See marginal_bits in cert/phases.py and phase_average in cert/observations.py. The code 7009 denotes these two slot counts. The result is the row two9 in cert/uneven.log.

In particular every single residue class of labels modulo five passes these tests, even with just 204 active labels for the smallest class. The complete-label, top-free and second isolated list counts are at least 2,20 and 4 respectively, checked in cert/layout.log.
