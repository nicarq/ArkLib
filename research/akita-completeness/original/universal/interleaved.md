# Three-column L3 test without earlier fixed activity

For the actual low-energy part of the test in triad.md, this removes the assumption of earlier fixed T₁ groups whenever at least 981 of the 1024 native blocks are active. The proof allows arbitrary ranks and arbitrary support within each block. It retains three distinct physical columns. They can share a tile. This differs from the five-class test, which takes distinct tiles. The real residual integral is still open.

## One remaining test

Use the fresh law, prices, flags, u and L of triad.md. Split each of the five intervals of a=171j mod 512 further by ⌊a/16⌋ mod 3. In each resulting class g use the weights qⱼ,w_g of that note. For f_g and d_g take OPTIONS in interleaved.py in interval order, then residue order 0,1,2, divided by 1000. Form F_g by the lower-bound recursion of triad.md using individual columns. Set

    r=1.005,    p=30,    c=.71 · 2⁻³⁹⁴,     Yⱼ=Lⱼ−9632,
    Tⱼ=Vⱼ−Lⱼ−5265 Iⱼ+1680 eⱼ,
    Zⱼ=f_g^p + c r^(9632+Yⱼ+Tⱼ).

All prices satisfy max(f_g,Pⱼ/uⱼ)^p ≤ Zⱼ by checking the active bins above .21 in triad.price_check. A sufficient condition for the third-level fresh target is

    E_fresh [1_S 1_G ∑g (w_g/F_g) ∑distinct i,j,k∈g
                    (qᵢ Zᵢ)(qⱼ Zⱼ)(qₖ Zₖ)] ≤ .791 · 2⁻¹³⁶.             (1)

This criterion works for any request with G the whole space. Indeed by the affine bound in triad.md, the score in (1) is at least .8 on S with p₃<1/40, off the price exception. With the G below, the price and G exceptions together cost less than .0021 · 2⁻¹³⁶, and .791/.8+.0021 < .992.

For N≥981 active native blocks, on a common G the actual low factors in this expansion satisfy for k=1,2,3 distinct columns of one class

    E_fresh [1_S 1_G r^(∑ Yⱼ)] ≤ Mₖ,     M=(1,147,9600,29000000).      (2)

No independence from T is used. To quantify what remains, use the packed single-plane h of triad.md at this r and put

    b = max over I,e∈{0,1} of c r^(9632+1024−5265 I+1680 e) h^(7+I−e).
    W = ∑g (w_g/F_g) ∑ₖ₌₀³ binom(3,k) f_g^(30(3−k)) b^k Mₖ.

The arithmetic gives W < .236 · 2⁻¹³⁶. This is the upper reference obtained by replacing each residual exponential by the indicated independent packed value and bounding the resulting low terms by (2). Thus an averaged upper comparison on the actual law within a factor of 3.3 of W would suffice. The multiplication by b in this diagnostic is **not** a proved comparison on that law. In particular the opening, images, middle and high digits generated from the same setup are unpaid.

## Two real moment comparisons

Fix an ordinary query and passing root proposal before setup. For the selected k columns set

    U=∑(2Dₐ−9632),     V=∑(2Dₐ₊₅₁₂−9632),    Y=(U+V)/2.

The following two estimates are on the same good submeasure of the original experiment, as in universal/tiltedsource.md. They use different marginal comparisons. They do not assume those auxiliary laws can be sampled simultaneously.

* In each of the five original intervals, L2 mask rows 24 through 28 use pairs t,t+4. All ten products are distinct with t≥68. Each missing product requires at least 22 inactive blocks on disjoint whole-packet lists. At N≥981 at most one pair is lost. Choose four surviving pairs by omitting one index. For 2Y, keep the four corresponding late mask rows, and apply the two-product comparison using each matched pair. No earlier group is used.
* For U and V separately, use the four late products on the same side of those pairs. Pair successive survivors in cyclic order starting just after the omission. Phase distances are at most three since index gaps are eight or 32. For each of the 15 classes use two low L1 rows with 20 active raw masks in each, as in universal/spacedlow.md. Each of the four disjoint lists has at least 36 candidates. Three lists with fewer than 20 actives would cost at least 51 inactive blocks. Use universal/threeanchors.md on a same-side late pair retaining one fixed native observation.

For a common good set use the intersection of all the rank tests of these comparisons. The union has at most 5·4+30·2·2·20 lists, with total loss below 2⁻¹⁶² by the same exclusions as tiltedsource. Require also the caps on U,V separately on every subset of size k in its class. Applying tiltedsource.separate(k,(2,2),20) and an even-order Markov test gives caps 12996,18366,23042, costing 2⁻¹⁵⁷,2⁻¹⁶¹,2⁻¹⁶⁵ per side and subset. These caps and the common rank tests define G. Their total fee also includes the rotationgain price exception once. On G each cap applies to Y.

For any polynomial square A on one of 2Y,U,V, drop the caps and L2 passage using nonnegativity. Write A in translated low digits x=0,…,15 where a scalar contributes z(x)=2(x−8)²−43 before its weight. The low digit extends before passage by the periodic formula of universal/weighted40.md. Take absolute Fourier coefficients **before** applying the L2 mask bounds at fixed X₂. This allows the polynomial to have coefficients of either sign. For a valuation bin starting at v in universal/dyadic.py let D_v(A) denote the sum of those absolute coefficients on the annihilator of that bin's product of subgroups. Put Pₘ(v)=2^(−cost(m,v)) there. The upper bounds on E_fresh [1_S 1_G A] are

    on 2Y: 1.001 ∑ᵥ P₄(v) D_v(A),
    on U or V: 1.001 ∑ᵥ P₂(v)² [raw(20,v)/SCALE] D_v(A).

For the paired line, the arithmetic-geometric mean on the four absolute characteristics retains one to its fourth power. The characteristic is real by mask symmetry. It is now legitimate to drop L1 passage and use the uniform late pair comparison for this nonnegative power. The same sum of four independent auxiliary masks acts on both grid products. Conditional on that mask sum, orthogonality retains precisely frequencies in the annihilator of its images, contained in the specified product annihilator by universal/valuation.md. The valuation tail prices the whole bin. No independence of the two sets of masks was used.

For a side, the same argument as the fifteen-class m=20 line of tiltedsource applies frequency by frequency after taking absolute coefficients. Use |abcd|≤(a²b²+c²d²)/2 for the two late pairs. Retain one of the two L1 low observations squared by the arithmetic-geometric mean. Drop L1 passage on these nonnegative factors. Expansion of the earlier power and the 20 active raw masks gives the factor raw(20,v)/SCALE from universal/blocklow.md and spacedlow. The two late factors each cost P₂(v) on frequencies with j=max(0,416−minimum valuation) in this bin. All frequencies with j up through the bin endpoint annihilate the specified subgroups. Thus their total absolute mass is bounded by D_v(A). Both lines allow the full grid density ρ⁶¹⁴⁴<1.001.

## A test by polynomial squares

For c′ independent auxiliary cells let H be the weighted sum of z, with 32 weights one and 96 weights two in each cell, all letters uniform. Define the Appell polynomials Pᵢ for these c′ cells by

    ∑ᵢ Pᵢ(x) tⁱ/i! = exp(tx)/E exp(tH).

In particular P₀=1 and Pᵢ(x)=xⁱ−∑ⱼ<ᵢ binom(i,j) Pⱼ(x) E H^(i−j). Integer binomial convolution gives the needed moments. In the paired line use c′=2k and argument 2Y, and on each side use c′=k and argument U or V. Let Aᵢ=Pᵢ². Use Bᵢ the upper expectation from the applicable Fourier line rounded up to an integer.

The pointwise majorant on Y≤cap is a positive combination of

    1,    Aᵢ(2Y)/Bᵢ,    (Aᵢ(U)+Aᵢ(V))/(2 Bᵢ).

Each basis function has integral at most one on the real submeasure. WEIGHTS in interleaved.py gives coefficients in thousandths, numbered 0, 1 through 52 and 53 through 104 respectively. For Y≤0 the constant alone suffices. For a positive integer interval [a,b] of length at most eight, evaluate the paired Pᵢ at 2a and the single-side Pᵢ at a. Keep an evaluation only if all Pⱼ for 0≤j≤i at that point are nonnegative. Then Pᵢ is nonnegative and nondecreasing to the right, by its translation identity

    Pᵢ(x+s) = ∑ⱼ≤ᵢ binom(i,j) Pⱼ(x) s^(i−j).

For the side term at least one of U,V is ≥a. Use just that square, keeping the denominator 2Bᵢ. Rounding the lower contributions down, the checker verifies that the sum is at least r^b on every interval. The coefficient sums are 146.723, 9589.992 and 28758675.572, proving (2).

## Checking the Fourier mass

For a single letter compute the scalar Appell sequence, using the same formula with H=z. For each frequency take an upper bound on the absolute transform of Pᵢ(z)Pⱼ(z)/(i! j!) by cosine intervals from l3/certificate.py. The sine part vanishes since z(x)=z(−x mod 16). By the generating series, independent-cell Appell polynomials on a sum are multinomial convolutions of those single-letter polynomials. Consequently the (i,i) coefficient of the product of these nonnegative bivariate tables times (i!)² bounds the desired absolute Fourier mass of Aᵢ. A weight two multiplies entry (i,j) by 2^(i+j).

For a subgroup (h,ℓ) from dyadic, each residue class of ℓ letters has values divisible by h with common quotient parity. The annihilator has frequencies 0 mod 16/h or 8/h mod 16/h with even parity of the second choice in each class. For h=16 all frequencies are permitted. Track these two parities through convolution, selecting even per class. At ℓ≤32 the weights within a class are identical. At ℓ=128 combine one group of 32 single weights and three groups of 32 double weights before selecting even parity. Multiply independent cell tables for the c′ cells.

Run python3 -BP interleaved.py with the paths in triad.md and a C++20 compiler. It builds bivariate.cpp in a temporary directory. All nonnegative table numbers are upper bounds represented by m·2^e with m zero or in [2³⁰,2³¹). Products before normalization are below 2⁶². Alignment and normalization round up. Input exponents are bounded by 2000 in magnitude, there are at most 768 letters and the total degree in either variable is at most 52. The exponent arithmetic fits a signed 32-bit integer. The final inequalities use integers and rationals only. Printed decimal summaries are diagnostic.
