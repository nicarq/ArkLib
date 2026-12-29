# Three rows with only an affine requirement

Use perprice.md, including its original-law placement of the exterior and the same trace, shape and admission hypotheses. The following alternative costs below exp(−92.3), separately from the previous comparisons and exclusions. It permits the complete omission of the regular algebraic tests on any fixed triple of the first six Z₂ rows. The triple still needs a **nonconstant** test. This does not prove an opening estimate for arbitrary honest data without any hypotheses. Use weak3.py with the previous checks, including tenmerge.py for the eight grade prices.

## Precise incidence hypotheses

Call the triple W and the other seven rows G. In each following incidence fix a nonzero character on at most 34 physical words, before the endpoint, with the same dummy convention and submeasure as in perprice.md. Impose the following bounds.

* For every character the probability of a constant polynomial is ≤2⁻³⁵⁰. A deterministic alternative is the sparse affine span test of bias.md extended to 34 positions. On W, a separate uniform comparison of 32 private low starts in the latest active row, holding earlier active rows and the other inputs of those starts, suffices at density ≤2²⁰ including selection. Indeed the 32 values must agree, costing 2⁻³⁷² by the rank-four pivot argument. Only these starts need be observed. There is no pencil or common-factor test here.
* For characters involving G, the probability of failure of the regular test of perprice.md is ≤2⁻¹³⁷. The good bound needs to be at most (Q/(Q−2))⁶(6/Q^(3/2)+1000/Q²), supplied by the displayed bias calculations of tenmerge.md and tenz.md. When using an ordered comparison on the Z₂ rows put W first.
* Use the same twelve integrated face assumptions and costs as perprice.md. In particular a constant probability ≤2⁻¹¹¹ for each face character in the retained eight rows is sufficient, using eleven private low starts through density 2⁸, or twelve through 2²⁰.

For each of the four regular numerator lists, delete weighted mass above 2⁻¹⁹² of constant characters by Markov, using ≤4·2^(192−350) total exceptional probability. For the low Hermite integral use a single list from the complete expanded polynomial, with the sum of the termwise absolute estimates in tenherm.py as denominator. For the exact and smooth powers use the analogous full absolute estimate. No union over characters is involved. Constant errors cost ≤2⁻¹⁹² of each full allowance. The regular nonconstant weak bound is 8/(Q−2). Thus 2⁻¹²⁴ for the Hermite integral and 2⁻¹⁸⁹ for the strong part of each other moment absorb the constant errors. The latter budget has room also for the averaged contribution of the bad G portion in the direct absolute cutoff.

## Bounding just the W frequencies

For a univariate polynomial of a sum of centered word functions, retaining only Fourier coefficients supported in W is exactly integration of that polynomial over independent uniform prime words in G. Thus one may bound the Fourier absolute sum of this restriction directly. Contributions are in addition to the usual strong full allowance, and use bias at most 1.01·2⁻¹²⁵. On W this prices every nonconstant character regardless of algebraic conditions. It is enough to bound the weak error separately from the constant error already charged to the full list.

For degree 14 use the standardized square polynomial of perprice.md. The absolute sum for a monomial of degree i after the restriction is bounded by

    ((3·224·16000 + 7·229152)/12000)^i.

Indeed on independent G words the exact centered function per row has absolute value at most 224(1536−513)=229152, and W uses the original Wiener bound. Take absolute coefficients of the polynomial. Use the original exact independent-grid price, since it is an upper bound for the mean of the nonnegative full polynomial under independent prime words.

For degrees m=32 and 34 use smoothfix.md. For G let M_l be moment(l,7)[l], which majorizes the absolute value of the l-th independent prime-grid centered moment, including odd l, by expansion with the same one-word absolute moment bounds as in finish3.md. In particular M₁=0. The restricted absolute sum is at most

    Σ_{k=0}^m binom(m,k) (3·237500)^k M_{m−k}.

Use 2375000^m for the strong full allowance and the usual moment(m,10)[m] for the independent distribution. The majorant thresholds and center remain unchanged.

## Intervals

Keep the low Hermite cap at 1350000. Use degree 14 from there to 1560000, degree 32 up to 1950000, degree 34 up to and including the direct upper cutoff 2300000. Integrate as in perprice.md with separate bounded-event charges for bad G frequencies, using its larger full T₁₂₄ values at the left endpoints. The degree-14 and both smooth lists each occur in at most eight such charges. For the direct upper cutoff the average bad G contribution 2⁻¹³⁷·8/(Q−2) is absorbed by the strong allowance itself. The face and exterior grades are unchanged. The resulting relative logs are ≤.265 for the main lower part, ≤.000143 for the seven other grades, ≤−14.35 for the main upper part. The total absolute exception including the endpoint cutoff is ≤exp(−94.29). The exact script gives the combined claim.
