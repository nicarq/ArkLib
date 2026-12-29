# A signed test on 40 positions before proposing L2 masks

Use any fixed input and ordinary query. Use the high ceilings and opening prices from [setscharge](setscharge.md). It has two remaining estimates under the [fresh law](outputlaw.md) through the first two successes. It observes the actual setup and X₂, without any L2 mask or point, selected or prospective. In particular all T₂ image values are available. **Both estimates are open.**

Fix a line of this table. Here r is the degree of the monic orthogonal polynomial below. The two right columns are the required bounds, on the mass violating the base test in units of 2⁻¹³⁶ and on the integral of the signed sum in units of sᵣ. Terms use at most 2dr response coordinates.

| positions | d | r | base limit | mass | integral |
|---:|---:|---:|---:|---:|---:|
|40|2|10|.490|.45|1|
|44|2|11|.490|.975|32|
|64|4|8|.758|.975|32|

The second bound is over the submeasure passing the base limit, and can exclude every prefix where X₂ is zero. No normalized conditioning factor is intended. The two estimates on one line suffice for the third field of [Stock.Challenge](../Challenge.lean).

## Scalar criterion

Write Yⱼ for the actual sum of two packed low and two packed middle energies of column j as in [columns](../columns.md). This is the sum over the response cells 3p mod 512=j of Dₚ and those with (3p+1) mod 512=j of Mₚ. In [setscharge](setscharge.md) take n=0,N=4 and use the **unrefined** subset caps H(S) directly. There is no transfer of middle excess to another column. Thus take v=Yⱼ. For d=2 choose h=4800 and the coefficient cⱼ=wⱼ/10⁹ with wⱼ=60 for columns 0 through 239 and 25 for all other columns. For d=4 use h=4750, wⱼ=1 and cⱼ=5/10¹⁶. Each tile has a single coefficient. The base is the residual of that construction, which uses only quantities known before L2 masks.

Off the same opening and high exclusions, the exact unconditional column test is bounded by

    base + meanⱼ cⱼ (Yⱼ−4h)₊ᵈ.

For d=2 charge the correction up to .485. For d=4 charge the fourth power mean of (Yⱼ−19000)₊ up to 4560, i.e. the correction up to 5·4560⁴/10¹⁶. Either sum with its base limit is at most 39/40. When X₂ is zero every Yⱼ vanishes, so neither correction can fail.

## Signed sum

At a fixed prefix, extend both squared digits periodically in the integer raw response z by

    D(z)=((z+8) mod 16−8)²,
    M(z)=((floor((z+8)/16)+8) mod 16−8)².

These match the actual digits on admission. Build Yⱼ as above on the full array of formal raw response coordinates, applying the weights 1,2,2,2 repeated before summing. Set

    S = Σⱼ wⱼ (2(Yⱼ−4h))ᵈ.
    A = 4·512·485000000 if d=2, and 16·512·4560⁴ if d=4.

Failure of the scalar criterion forces S>A, since the powers are even. In S one may also replace 4h by any smaller center chosen separately per column before L2 masks. The threshold and reference polynomials remain unchanged.

Define the reference law by independent uniform radix-16 digits for every low and middle occurrence. Its use here only defines constants. For S using the original center let Pᵣ be the monic polynomial of degree r orthogonal to all lower powers in this reference law, and sᵣ its squared norm. [weighted40.py](weighted40.py) computes the moments by binomial convolution. Each column contains 128 blocks of four independent digits with weights 1,2,2,2. Center the doubled weighted square sum, translate by 2(19264−4h), take every d-th moment and multiply by the appropriate powers of wⱼ. Convolve 240 and 272 copies respectively. The checker verifies the monic three-term recurrence by checking all orthogonality equations and positive norms. In the expansion about A every coefficient of Pᵣ is positive. The verified ratios Pᵣ(A)²/sᵣ exceed or equal 2¹³⁷, 2¹⁵⁰ and 2¹⁴⁹ respectively.

Use the normalized Fourier expansion of Pᵣ(S)² on the formal words modulo 256. The signed sum in the hypothesis is obtained by multiplying each Fourier coefficient at frequency t by

    ∏_{b<30} φ(R_bᵀt),     φ(v)=2⁻⁹⁸ Σ_{B} ∏_{j∈B} cos(2πvⱼ/256),

and summing over t. Here B ranges over the original initial colex segment and R_b is the linear map from a mask in row b to all integer response coordinates via the negacyclic products in [Stock.response](../StockSource.lean) with the fixed X₂ row. This uses only X₂. Each term in the polynomial before Fourier expansion involves at most 2r of the Yⱼ sums and at most 2dr scalar positions. A single squared digit is a one-coordinate function, so the Fourier expansion does not increase these supports. No absolute values are taken inside the signed sum.

By the independent signs and colex supports of [Stock.laterMask](../StockSampler.lean), this expression is exactly the expectation of Pᵣ(S)² on one prospective L2 proposal, hence nonnegative. Markov and positivity of the expansion about A bound the scalar failure mass by the integral divided by Pᵣ(A)², with the admission indicator dropped. Adding the base mass gives at most .98·2⁻¹³⁶ on each line separately. Apply [Stock.third_of_moment](../MomentLaw.lean) with E the opening and high exclusions from setscharge. Here B is the respective pre-mask base condition. Use g=0 at zero X₂ and otherwise the prospective squared polynomial divided by Pᵣ(A)². The cases on B inside withBase bound a failure on a bad prefix by one. The proof above supplies boundsThird on the others. The Lean theorem checks this last transfer under its hypotheses. The numerical comparisons and estimate on the exclusions are written proofs with arithmetic checks.

## Diagnostics

After the setscharge prerequisites run the checker without arguments, or supply the same v1 JSONL file. On the 142 saved records the largest bases were below .489623 and .757787 respectively. The largest positive-part quadratic correction was below .019994, and the largest positive-part fourth power mean was below 1196. These checks use the true Yⱼ in the scalar criterion, not the reference values. They neither compute the signed integral nor establish the probability bound. The parameters were selected with the help of the records.
