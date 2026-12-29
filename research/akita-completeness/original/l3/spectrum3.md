# The conditional L3 table from three image planes

Use the finite Fourier proof in l3/spectrum.md and its existing conditional.txt, with **no change of table or protocol**. It suffices that each column have any three independent uniform packed digit planes from different T₂ images. The other cells of the column may depend arbitrarily on these images. In the projection version one may instead take any n=3,4,5 images with total scalar rank deficiency respectively at most **0,15,30** out of 128n field words on a given earlier affine observation. Only a single-column comparison is used. The total exceptional mass across all 512 columns is at most **1.001·2⁻¹⁴⁸** including field density. Run spectrum3.py alongside l3/spectrum.py.

More generally the same argument works on a reached good submeasure admitting the stated marginal upper comparisons at factor 1.001. The choices and number of images must be fixed before each relevant comparison, or controlled by disjoint cases of total mass at most one on an earlier observation. There is no need to condition on the rest of the cells for these marginal comparisons. For columns without such a comparison use the unconditional table fourier.txt. This is a statement about the conditional-table price at the realized column energy, not a tail estimate for that energy.

## Coefficients and weighted frequencies

Write M=1024 and use the same 67 rational tilts q and single-cell transforms F as in spectrum.md. For a fixed high frequency j with 40≤j≤512 let S(z),D(z) be its two polynomials of degrees two and four, respectively. All coefficients below use the upward rounding of spectrum.py. Under the uniform grid the existing two-support expansion gives directly

    E |F|² ≤ c(q,j) = [z⁶²] S(z)³² D(z)⁴⁸ / 2¹⁹⁶.

Indeed every product of colex supports occurs in the expansion with total selected size 62. Each contribution is bounded by the corresponding product of absolute expected factors before summing. Taking the exact coefficient retains the degree constraint. There is no estimate here for a different support distribution. The bound applies after any one fixed rotation.

For the exact integer computation multiply the two polynomials by GRID=10⁹ each. With A=S³² D⁴⁸, let B=SD and J=z(32 S′D+48 SD′). Then zBA′=JA. Starting with the constant term of A, the checker computes the coefficient at h by

    h B₀ Aₕ = Σ_{k=1}^{min(h,6)} [Jₖ−(h−k)Bₖ] A_{h−k}.

All divisions are exact. The denominator for c is 2¹⁹⁶·GRID⁸⁰.

In the upper-frequency comparison retain the factors

    w(q,j) = 1 / (5 |1−q exp(2πij/M)|).

Define R(q) by averaging the product of the n values |F| times w over rotations and all M frequencies, with the low frequencies set to zero. This replaces the uniform upper bound by five in the old proof, since the term in the Fourier bound after the same deterministic remaining factors is now exactly bounded using 5R(q). The threshold R(q)≤2⁻²⁰ therefore gives precisely the same correction in enhanced.py.

For any fixed rotation and frequency the n transforms use independent grid planes. Their product has L² norm at most c(q,j)^(n/2). The triangle inequality in L² across frequencies and then rotations gives

    ‖R(q)‖₂ ≤ Bₙ(q) = (1/M) Σ_{j=40}^{512} (1+1{j<512}) w(q,j) c(q,j)^(n/2).

At no point are the rotations or the frequencies assumed independent. The checker uses the upper cosine endpoint to lower-bound 25((1−q)² + 2q(1−cos(2πj/M))), and rounds each square root upward at denominator 2¹⁹⁰. It verifies by integer inequalities, for d=0,15,30 respectively,

    512 · 2^(40+4d) Σ_q Bₙ(q)² < 2⁻¹⁴⁸.

The base-two decay before the 4d loss is approximately 148.735, 209.436 and 269.918 bits. Markov on R(q)² and the union over the 67 tilts are included. For varying n per column apply the sum over tilts first on that column, giving the same upper bound divided by 512 for every allowed choice.

Finally use the missing-digit argument in spectrum.md: at a single column each omitted field word contributes just one digit. Independent completion pays at most 16ᵈ by covering all missing choices. The field-to-grid comparison uses at most 128n field words. Restoring it and summing the column bounds proves the assertion. With d beyond the table a single extra missing field word costs a factor 16 at this step. This calculation alone never grants a joint comparison over several columns that use different digits of the same word.
