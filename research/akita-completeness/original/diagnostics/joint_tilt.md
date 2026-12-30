# A joint bound after observing low residues

Start with [the surviving ordered count M](movement.md#what-remains-to-prove) at `db1e4014f`. The sufficient estimate is E[M] ≤ 4054/2¹⁵⁰. Fix the actual earlier tape, points, earlier proposals through X₂, fresh L₂ supports and the auxiliary pairing data. On earlier failure the count is zero. Use the same pre-passage signs, without conditioning on any gate. By [Stock.response](../StockSource.lean) and [Stock.laterMask](../StockSampler.lean), for any selected vector of raw letters we have

    Y = C ε,    εₖ = 1 − 2sₖ,    s uniform on 930 bits.

C has the actual wrapped tap coefficients. On passage Y = ℓ + 16m + 256h with the original balanced digits. The three squares at position t and site i receive weight one for i divisible by four and two otherwise. They enter columns 3t, 3t+1 and 3t+2 modulo 512 [in this order](../columns.md). The offsets and all image readings stay fixed. This includes residual rank zero. For every other rank integrate over the frozen data with their actual mass.

## Five disjoint bases

Choose an r-bit label Z = As + c over the binary field. Suppose the columns contain five disjoint bases. That is, five disjoint sets of r sign indices give invertible square submatrices. The remaining columns may be arbitrary. The rows need not be individual letters. In particular, Y modulo four determines a bit per letter, since Y ≡ C1 − 2Cs modulo four. The resulting bits are observations of the low digits.

**Claim.** Z is uniform, and on every fiber, for every real vector u,

    E[exp(⟨u,ε⟩) | Z = z] ≤ exp(‖u‖²/2).                       (A)

Consequently, any real projection of Y has the usual upper exponential bound with the **same** quadratic form CCᵀ, even if the projection is chosen based on the observed label. There is no reciprocal probability penalty for this conditioning. It does not assert independence or allow the passing filter inside the conditional law. A smaller set of label rows is enough when ranks drop. At r = 0 the statement is the unconditional sign comparison.

**Proof.** One basis proves uniformity by fixing all other bits. For a given z, expand 2ʳ times the label indicator as the sum over all binary y of

    (−1)^⟨y,z+c⟩ ∏ₖ εₖ^⟨y,Aₖ⟩.

Summing the two characters of each bit gives this identity directly. Multiply by exp(⟨u,ε⟩−‖u‖²/2) and average over fair signs. In absolute value each term is a product of factors

    f(v,0) = cosh(v) exp(−v²/2),    f(v,1) = |sinh(v)| exp(−v²/2).

For every real v, f(v,0)⁵ + f(v,1)⁵ ≤ 1. Indeed for v ≥ 0 put t = tanh(v). Differentiation gives v ≥ t + t³/3 + t⁵/5 because the derivative of the difference is t⁶. The following identity yields t + t⁴ ≤ v(1+t⁵).

    (t+t³/3+t⁵/5)(1+t⁵) − (t+t⁴)
      = t³((t−1/2)²(t+1) + (t−5/8)²/5 + 1/192) + t⁸/3 + t¹⁰/5.

Thus the derivative of (cosh(v)⁵+sinh(v)⁵) exp(−5v²/2) is nonpositive. Its value at zero is one. Symmetry gives the absolute-value version.

Every factor outside the five bases is at most one. For each y bound the product of the five remaining block products by the average of their fifth powers. On each block y runs through all bit strings exactly once. The sum of its fifth powers is the product of the per-coordinate two-term sums, at most one. This proves (A).

Four bases do not suffice for (A) in general. Fix the parity of four signs to be even. At equal positive v the left side is cosh(v)⁴+sinh(v)⁴. Its fourth order coefficient is 8/3, exceeding the coefficient 2 of exp(2v²). This concerns the sufficient basis count alone.

## Formal scope

[JointTilt.lean](JointTilt.lean) verifies `fifth_moment`, `five_blocks` and `tilted_atoms`. The last result takes a character expansion with coefficients bounded in absolute value by one, with each read map a permutation on the bit cube. Its conclusion is the normalized exponential sum bound. It covers exactly the five blocks. The identification of the label indicator and deletion of the remaining factors in the absolute sum are the written steps above. No premise giving the desired exponential bound is used. The development is private and independent of the stock comparison build.
