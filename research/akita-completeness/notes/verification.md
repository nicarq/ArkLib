# Covariance verification record

The initial in-memory computation was a hypothesis. The reproducible scripts in this folder supersede it. This record includes failed checks.

## Errors and corrections

The exploratory degree-64 grid used the left edge of a strip to decide how many vertices to cache. The next column was sometimes taller. That rule covered 2,956,429 cells. The corrected right-edge cover has 2,956,812. The unpadded grid omitted 383 cells of the claimed cover. The upper sum increased from about 0.00004269768 to 0.00004277131. The relative upper bound increased from 0.001867175 to 0.001867537. Retain the rounded 0.00187 bound. The degree-128 rule already covered the right edge. The test suite reproduces the incorrect count as a negative control. The exact geometric region is smaller than the padded slope approximation, but we take no credit for that.

The second computation used a wider angular cover and an integration limit of 5376. Its first degree-64 mesh at spacing 1/3 failed the chosen numerical upper-bound check. The failed run did not print a value. A refined spacing of 1/4 passed the original check. No threshold was relaxed. The first calculation uses its own grid, upper-sum method and integration limit 5120. The second computation remains a check of the same mathematical approach.

An initial standalone Lean run reported one deprecation and an unused section instance. The final file uses the current import and omits the unused hypothesis. The replay treats warnings as errors.

## Points raised in the mathematical consultation

[Claude's unedited answer](covariance-answer.txt) was a source of objections. It is not a proof or a sign-off. No tool or repository access was given to the model.

1. A coefficient of magnitude two doubles the real argument of a cosine. It does not double the root exponent. The angular harmonics at order $2k$ remain bounded by $2k$. Exact enumeration includes mixed supports through order $d-1$.
2. All evaluation frequencies of $X^d+1$ are odd. More directly, the signed permutation with $u=1+d/\gcd(i-j,d)$ fixes entry $i$ and negates entry $j$. The enumerator verifies all ordered distinct pairs.
3. The actual accepted set need not be invariant under these permutations. Its inclusion in the invariant set and positivity of the integrand suffice.
4. The factor $1/2$ counts conjugate pairs. The bound transfers an unnormalized sum over a subset, with no subtraction of a quadratic form evaluated at the boundary.
5. The spectrum is a finite set of $d$ odd-root evaluations. The continuous variable is the Fourier dual used to bound the mass at one root.
6. The energy inequality bounds $x(J_0^2+J_1^2)$ pointwise. The exact integrated-square identity in [the calculation](../annulus.md) then supplies the mean separately. No monotonicity of $x(J_0^2+J_1^2)$ is needed.
7. Full without-replacement coefficient extraction precedes the product bound. Every upper sum includes the reciprocal support count and the radii powers. A loose pointwise bound is allowed because the integrated value is checked.

Earlier tool-free discussions suggested a characteristic-function calculation and warned about Taylor cancellation. The computation uses exact rationals and an even polynomial upper bound integrated against the full moment distribution. No small uniform remainder is assumed. An earlier suggestion to transfer a Gaussian correlation inequality directly to rounded integer responses was discarded.

## What remains to verify independently

The analytic proof and Python implementations share definitions and the same reduction. Those parts have not been checked by a proof assistant or an independent human cryptographer. The theorem assumes the mathematical filtering law. The Rust implementations were read at a pinned revision and the tables checked, but the Rust compiler, random oracle, byte decoder, table-lookup implementation and optimized backends are outside this proof. The claim is about conditional expectation before nonce selection. It says nothing by itself about the probability of a particular digit depth or the joint event in (340).
