# Including the ninth row in the donor integral

Use imagehash.md with its opening-free integral, the original weak or damaged lift and an additional choice r in 16,…,22 made from the fixed root data. The following sufficient test uses only F, the first 65 multipliers of X₁. Use the two big CRT signs of universal/grouped.md and the notation T₁[t] for the setup product of F[t].

* For some i in 0,…,8, put tₖ=4+8(k−16)+i for k=16,…,22. On at least one big sign, F[tᵣ] is outside the span of the six F[tₖ] with k≠r.

Choose any witness by a deterministic rule. In particular this condition holds automatically if any of the nine local seven-row matrices has rank seven on one sign. It also holds if row 9 comes from exactly one nonstructural X₂ row. If all are inactive, use the five-row design and price row 9 by zero instead.

In the five-row layout replace the donor in the block [16j,16j+16), j=1+5(r−16), by row 9. That is precisely T₂(r,4) and T₂(r,5), hence two high products. The counts in row order 6,7,8,9,10,11 are

    (64,112,96,16,160,48) for r=16,19,20
    (64,128,96,16,144,48) for r=17,18,21,22.

Use the corresponding mask and matrix estimates. The omitted pair of tiles M is unchanged. The T₃ donor price now covers all 48 readings from rows 6 through 11, including row 9. The same grid and setup allowances suffice. With Test 1 of smallgamma.md alone the T₃ energy assumption in the no-B₃ estimate can consequently be dropped on this event. No assertion is made here for the probability of Test 1. Run sixhash.py with PYTHONPATH starting at original/universal.

## Extra high products through the complement

First add the products of row r on bands 4 and 5 through the remaining eight rows among 12,13,16,…,22. Use directions on the corresponding band with D₀ unchanged and exterior root corrections as in universal/outerbands.md. Before observation, on the original prefix marginal with root proposal and L1 point fixed, condition just on the six T₁ readings at the corresponding offset i. The readings are big-ring linear on a uniform prefix. The indicated sign of T₁[tᵣ] remains uniform given those six readings and its own opposite sign. In particular the 1024 consecutive words at the indicated end, or any such half in the whole-product case, are uniform, since the free sign projects bijectively there.

Restrict the small setup band to offsets in the segment of the X₂ multipliers corresponding to i. These are exactly the half products for i=0,8 and whole products otherwise. On each small sign an obstruction on that band requires a nonzero dual λ on row r. On the restricted offsets its pullback lies in a scalar space of dimension at most 511+8·64 from D₀ and the eight other rows. Indeed we may use just one small sign of the setup there. The other six raw multipliers on this segment are fixed by the conditioned readings, and the two opening rows by the earlier data. The contributing D₀ coefficients are fixed by the input and query. For fixed λ, multiplication in the small sign field is invertible, so the projected short row lies in a space of at most this dimension. At each scalar pivot on that projected row there are at most 33² choices, by the packed pairs a±ιb and short injectivity of grouped.md. Such pivots determine the entire short segment and hence the 1024 field words. Allowing q⁶⁴ possible duals and both signs and bands leaves failure mass <2⁻²⁰⁰⁰⁰.

The earlier native ranks or actual restrictions are not retained in this incidence estimate. On passing leaves the band directions preserve all other bands, D₀ and the 256 big prefix slots. The 126 outer products can be corrected next by outerbands.md preserving all nine indicated rows. This proves the enlarged conditional projection at fixed X₂, prefix and all remaining T₂ readings needed in the integral. The fixed-row test can alternatively be replaced by the actual two projections through D₀ and the eight indicated rows on the two high bands as a pre-T₂ test, with no failure price for missing this alternative. Neither version additionally requires a reduced B₂ projection on the first band.

## Shorter polynomial for the ninth-row tilt

Use the exact same second B₂ correction before the substitution, keeping the entire first 4096 ordinary cells and all T₂. The hash comparison prices the actual first B₂ as in imagehash.md, with the new two products among the 62. The setup triangular order only uses the congruence of the addresses and the omitted columns, so is unchanged. Until applying the comparison keep all relevant indicators as in that note. There is no extra presumption of a conditional uniform law after observing B₂.

For the eight row-9 readings let x be their digit energy and let

    a=8·224·1540,   b=8·115248,   w=8·224·(16204+513),   n=176.

Then 0≤x≤a, and x has additive Wiener norm at most w by imagehash.md. In both positive observables replace exp(sx) from above by

    P(x) = Σ_{i=0}^{n−1} (sx)^i/i! + exp(sa) (x/a)^n.

This is termwise domination of the exponential tail. The coefficient sum after pullback is bounded by the same expression at w, below 2⁹⁶⁶ at all indicated tilts. Its uniform field expectation is at least one. Use the old true exponential for every other donor row.

For the uniform-price upper bound extend to the full grid once, by positivity. The independent grid mean of x is b. Its exponential moment is at least exp(sb). The last term of P under this grid costs at most 2⁻³⁰ times that moment, since

    exp(s(a−b)) (b/a)^n E_grid exp((n/b)(x−b)) < 2⁻³⁰.

Here we used log(x/b)≤x/b−1. The script checks the independent one-word moments by upper bounds rounded outward after repeated squaring. The two Hölder powers together pay this factor once.

With 966 in place of 3780 for row 9, repeat the two absolute envelope estimates of imagehash.md. Count the relevant masks only on rows with active frequencies when the first B₂ dual is zero. Even with all seven possible layouts and both integrals the expected sum is below 2⁻³⁵⁰. Thus the simultaneous setup exception at 2⁻¹²⁸ is below 2⁻²²², before the direct projection prices. The combined multiplicative excess (1+2⁻¹²⁸)(1+2⁻³⁰) is less than a single η=2³²/q. As in universal/lastpair.md the 62 grid extensions plus the later two in the M marginal use far fewer than the 300 product allowances. Any trace-level marginal densities are paid separately in the trace estimate. The total rank and hash cost before the M-only argument remains below its 2⁻¹⁷² allowance.

Once these rows are priced, only Z of smallgamma.md still uses the first 4096 setup cells beyond the readings needed by the earlier moment. Apply its first test and integrate Z, retaining the actual T₂ complement, D₂ and 64-cell prefix. Then use the two branches of the paired estimate as usual. The r=18 choice does not touch Y(18,8),Y(18,9). The M marginal never needs to vary an added high product through its full exterior.
