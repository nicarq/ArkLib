# A limit before the read-count inequality for middle energies

Consider the **full** early and late counts, including the four L1 low rows, on the original parts of [steppedmiddle](steppedmiddle.md). The nonnegative tap polynomials H already cause the following lower bounds on the method's charge for R>2056.

| Choices allowed at each mode | Charge strictly above |
|---|---:|
| [Consecutive triples with an early row](triplemiddle.md) | 2⁻¹⁰² |
| Also [adjacent pairs](adjacentmiddle.md) | 2⁻¹¹⁰ |
| Also [one late reading](steppedmiddle.md) | 2⁻¹²² |

The comparison permits a choice between direct and projected terms and all the sample lengths of [mixedmiddle](mixedmiddle.md). These are limitations of an upper estimate. They give no lower bound on Akita failure. In particular they do not exclude using the original conditional characteristic in place of the tap polynomials, or exploiting cancellation across frequencies.

## Which charges are covered

Fix an individual response character of a part, with arbitrary labels modulo 256. Write θ=2π/256 and bⱼ(X) for its tap arguments on one packed row X. Let the raw letters of X be independent uniform balanced radix-16 digits. For each direct power m, on a cylinder C with optional positions I and draw count k, use the polynomial H of steppedmiddle with n=|I|. Define

    D_C(m) = E_X ∏_{j∈I} H(2θ bⱼ(X)).

This quantity is nonnegative and at most one. The method first bounds the cylinder moment by D_C(m). Its mixture price uses at least

    (Σ_C a_C D_C(m)^(1/m))^m ≥ a₀^m D₀(m),                         (1)

where a_C are the original cylinder probabilities and cylinder zero has the first 126 positions optional with k=31. One may price unused cylinders at one. The subsequent read-count, Fourier, label and cylinder Hölder bounds in [dual](dual.md) and steppedmiddle only increase the upper estimate starting at the left of (1). The same is true of the joined-label refinement in mixedmiddle. There the joint and separate bounds are both applied to the step distribution of H, so even their minimum on a label pair still bounds this step calculation. Its later aggregation bounds the sum of those mode prices. No assertion that the original conditional mask integral is at least D_C(m) is required.

For one early reading use power 7 or 8. For the late readings allow the indicated choices among the lists

    (2,2,1), (2,2,2),      (3,2), (3,3),      (5), (6).

The direct prices multiply. Omitted readings and omitted factors cost one. The product of the a₀ factors in (1) is at least a₀¹⁴.

For the optional low comparison use H at m=4, n=121, k=29. Put

    L = E_X ∏_{j=0}^{127} H(2θ bⱼ(X)).

The projected price of the low term alone is at least L. Indeed, for each retained cylinder first omit unavailable factors, which are in [0,1]. The sampling inequality bounds this product by an average over tap classes with raised powers, pointwise on every grid. At fixed parities the projected price bounds the average of this sampled product under independent uniform logical digits of those parities. It is a uniform bound in the parity vector. Averaging it again over independent fair parities gives the independent digit grid used in L, since the distinct logical positions of this row are read once before packing. Residual cylinders at cost one satisfy the same inequality. Thus the projected main price dominates L times the direct price at (1), before adding any pullback error. The direct alternative alone satisfies this too since L≤1. This argument applies separately to every choice of sample length. The additional ratio error in triplemiddle is nonnegative as well.

## A common comparison across the choices

On cylinder zero write z=1−cos(2θ b), p=31/504 and

    H_m(z) = 1−mpz+β_m z².

The checker verifies H₈≤H_m for 1≤m≤8 and β_m=0 for m≤5. Take a parameter λ respectively 2, 9/4 or 8/3 for the three lines of the table. Let

    J(z)=1−λpz,       D=E_X ∏_{j=0}^{125} J(1−cos(2θ bⱼ(X))).

These factors lie in [0,1]. The earlier factor D₀(m) dominates D₀(8). The product of late factors is at least D³, as follows.

* For a triple, J≤H₂≤H₁ suffices.
* For either permitted pair, J³≤H₃² pointwise. Multiply this inequality across taps. Then Jensen for power 2/3 gives D≤D₀(3)^(2/3). Use H₂≥H₃ for the shorter pair.
* For a single late reading, J³≤H₆ pointwise. Now Jensen for power 1/3 gives D³≤D₀(6), and H₅≥H₆.

Both cubic inequalities hold on 0≤z≤2. Subtract J³ from the indicated right side and divide by z. The result is a quadratic with positive leading coefficient. Its derivative is nonpositive at the right endpoint, so that endpoint is a minimum. All these tests use rational coefficients in [step_obstruction.py](step_obstruction.py).

Use five independent grids of uniform radix-16 letters on all physical cells, each acted on by one auxiliary convolution shared across every cell. For the first grid use H₈ at 126 taps, for the next three J at 126 taps each, and for the last grid the low H at all 128 taps. The actual tap coefficient is 2U. For a polynomial 1−az+bz² take independent symmetric U with

    Pr[|U|=0,1,2] = (1−a+3b/2, a−2b, b/2).

Put U=0 at absent taps. The character of the sum on every part is D₀(8) D³ L. Add the independent common translation 128+z of [pair_obstruction](pair_obstruction.md). Mix this auxiliary response with weight a₀¹⁴ and an independent uniform response modulo 256 otherwise. On every part its nonconstant characteristic modulus is bounded by each charge above. The constant characteristic is one.

Consequently every pointwise upper bound on the event by a sum of part tests costs at least its probability under this common mixture when charged by absolute Fourier coefficients times those prices. The constant coefficient can retain its sign. For moments the same comparison applies before the norm and threshold inequalities. It also applies when upper estimates are combined by taking the smaller charge at each total mark count, since the two charges each bound that mark count's absolute Fourier sum against the common characteristic.

## Probability on the auxiliary law

Require that among the 632 available U values exactly 37 have absolute value one and all others are zero. Its probability is the degree-37 coefficient in the product of the linear factors (1−a+3b/2)+(a−2b)x, one per available tap. Conditional on the magnitudes the signed coefficients are independent and symmetric, all have absolute value at most two, and their total square is s=148. Thus the smoothing argument of pair_obstruction applies directly, without any field-grid loss. It gives a lower bound on the conditional weighted mean physical excess over 4816 of

    224 [26.1·.998 exp(−.006615·7s/4) − 16·.993612^(12s)] = b.

The conditional probability of R>2056 is at least (b−1028)/(9520−1028)>.0027. Multiply by the degree-37 coefficient and a₀¹⁴ to obtain the table. The checker replays the smoothing tests and these inequalities using rational arithmetic.

These bounds cover a particular family of tap estimates on independent digit grids. They do not exclude using other upper bounds on the actual cylinder integral in place of (1), changes to the physical response comparison, or estimates combining the base and middle events.
