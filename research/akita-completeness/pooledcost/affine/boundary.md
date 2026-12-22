# The eleven boundary coefficients of block 6

This strengthens the dimension g in [the row argument](rows.md) for the same block-6 comparison, with all A0 high observations retained. In particular the charge of d=2047 on native words is unchanged. The result combined with the row argument gives 143 bits for every two-component character in response blocks 0–11 through Δ=7. At Δ=8 only the first two targets of block 6 can require 85-bit prices. Both meet that threshold.

## Shift the ordinary observations too

Use exactly the high quotient defined in [the repair proof](../strips/repair.md) and the last-coefficient convention of [the shift proof](../residues/shifts.md). The proof uses the actual ordinary products. Write mᵢ for the L0 mask in big row i, Mᵢ for its root-matrix row and zₐ for the fixed L0 response at tape address a. Regard Zⱼ=(zₐ[j])ₐ as the vector of single-field coefficients, supported at polynomial degree zero. Put

    Pⱼ = Σᵢ mᵢ[j] Mᵢ − Zⱼ,         Bₜ = Σ_{j>t} X^(j−t−1) Pⱼ.

The ordinary high coefficient at index 2048+t has tape functional Bₜ. Indeed multiplying a tape polynomial by an ordinary scalar polynomial p to read that high coefficient uses p[j] times the coefficient with index 2048+t−j. Its last-coefficient multiplier is X^(j−t−1). Apply the same calculation on the output MᵢU, then compose with Mᵢ in the big ring. The convention B₂₀₄₇=0 is harmless. Let Aᵣ span the B₈ₖ₊ᵣ for 0≤k<256.

Let L consist of all tape functionals supported at degrees 0 through 10 on every address. Define H as the span of the 256 B₈ₖ, one X⁸B₀ and the 63 vectors

    X⁷ Σᵢ mᵢ[8k] Mᵢ,     1≤k≤255, 4 divides k.

Thus dim H≤320. For each original filter hᵣ we have hᵣ Aᵣ ⊆ H+L. For Xʳ applied to B₈ₖ₊ᵣ compare with B₈ₖ. The missing summands have j in (8k,8k+r], so only the Zⱼ parts occur because the L0 masks have stride 32. Their degrees are below r. For the additional shift X^(8+r) with r<4 and k>0 compare with B₈₍ₖ₋₁₎. Missing terms then have degrees 0 through 7+r≤10. At most j=8k can contribute a mask term, exactly at degree seven. For k=0 compare to X⁸B₀ in the big ring. Only the Zⱼ terms for 1≤j≤r are missing, at degrees 8 through 7+r. This gives the asserted containment even with a wrap in X⁸B₀. [edge_shift.py](edge_shift.py) checks the indices.

## Count the target-supported part

Use the notation Vᵣ, Z, Wᵣ and z=dim(V₀∩Z) from [the shift proof](../residues/shifts.md). The enlarged intersections are Eᵣ=(Vᵣ+Aᵣ)∩Wᵣ. They directly count all obstructions to the image of the translations preserving both T_D and the A0 high coefficients on D. This follows by duality as in the projection calculation of [the projection argument](../lanes/projections.md). Restricting the desired image to triples and zeros costs at most this codimension.

For both active components the filtered sums of elements of Eᵣ lie in

    W = (V₀ + H + L) ∩ Z.

Project V₀ to the addresses outside the target. Its projection has dimension at most 32768−z and is invariant under simultaneous shifts by 8. The subspace there supported in degrees 0 through 10 has dimension at most ⌊(32768−z)/128⌋ by taking 128 disjoint shifts by multiples of 16. To count (V₀+L)∩Z, the V₀ summand must project to one of those outside low-degree vectors, and the kernel of the outside projection on V₀ has dimension z. The outside projection of the L summand is then forced. Its remaining freedom is at most 11·64=704. Adding H costs at most another 320. Thus

    dim W ≤ z + 704 + ⌊(32768−z)/128⌋ + 320.                   (1)

## Why there is no separate determinant loss

Let Φ be the square map from the eight Wᵣ summands into Z, applying the original hᵣ. On a single target address, write Y=X¹²⁸ and use the chunk coordinates of [the shift proof](../residues/shifts.md). The matrix is A+YB. Only the first eleven rows of B may be nonzero. At Y=−1 the specialized matrix A−B is invertible by the original 128-column packed determinant and the active character multiplier on both small components. Multiplying on the right by (A−B)⁻¹ leaves the image unchanged and gives

    I + (1+Y)D,      D=B(A−B)⁻¹.

The image of D on a constant chunk lies in its first eleven coefficients. Take the quotient by the image of this polynomial matrix over F[Y]/(Y¹⁶+1), and let b be the inclusion of constant chunks followed by quotient. Multiplication by Y acts on the quotient, since the image is a submodule. There

    b(x)=−(1+Y)b(Dx).

Hence rank b≤rank(bD). As im(bD)⊆im b, the two images coincide. This implies im b is invariant under Y by the same displayed identity. The Y shifts of constant chunks generate the quotient, so im b is the whole quotient. Since im b=im(bD), the first eleven coefficients of just the degree-zero chunk suffice. This argument applies separately on every target address. It is formalized as BoundaryShift.cokernel under the linear relation, low support and generation hypotheses.

Consequently im Φ + W = Z, since W contains the first eleven coefficients of each target address. As Φ is square,

    dim Φ⁻¹(W) = dim ker Φ + dim(im Φ ∩ W) = dim W.

Thus Σᵣ dim Eᵣ ≤ dim W, with no additional term from the kernel. BoundaryShift.absorb proves the corresponding subspace bound. This argument avoids any claim that the filter itself is invertible over the big ring.

At δ≤8 use z≤17408 from the native shift count. Formula (1) is nondecreasing in z, so its right hand side is at most 18552. At least one class has obstruction dimension at most 2319, giving g≥21·256−2319=3057. This last implication is checked by BoundaryShift.blockSix. At index j in the ordered list use the sharper bound

    z ≤ min(16384+128δ, ⌊32768/j⌋).

This ordering is fixed by the root and valid for each character.

## One component

For a single active component instead use the original injective doubled filter on the two copies of Wᵣ, with the extra shift X⁶⁴ on the second copy. Apply the same containment using L+X⁶⁴L and H+X⁶⁴H. The low support is now in degrees 0–10 and 64–74. Use 64 shifts by 16j with 0≤j<128 and j mod 8 below four. All shifted supports are disjoint without any wrap. Thus

    2 Σᵣ dim Eᵣ ≤ z + 1408 + ⌊(32768−z)/64⌋ + 640.

The single-component estimate needs only this injectivity. Use g≥128·21 minus the floor of the right side divided by 16.

## Checks and boundaries

Run `python3 -B capacities.py` and `python3 -B edge_shift.py`. The first verifies the carry constants and the general row argument. The second uses the shifted ordinary functionals. [edge_shift.log](edge_shift.log) gives lower bounds in bits, truncated at 200. In the tight case δ=8, index one and b=85 the weight 114 gives total price 9429 against 64·114+2047+64=9407. The room is 22. For δ=7, index one and b=143 the room is 313. For δ=8 and b=143 the first two margins are −549 and −296. Their certified exponents are 87 and 104. This is why the lower-degree prices remain useful.

The last rows in the log give upper bounds on required splits from this route alone. They can be combined with any stronger established one-component estimates. These are marginal bias estimates on [the extended law](rows.md). The application of [BoundaryShift](../pool/modules/BoundaryShift.lean) to the actual observations is a written argument.

## Checked tight-case budget

[AffineMaskBudget.select](../pool/modules/AffineMaskBudget.lean) formally chooses the good subset at the 85-bit threshold. Its input functions K and D are the monotone ranks in rows.md. The group counts satisfy Σ 4(hᵢ−14)=64. Its `gain` is exactly 8000 times L(n). Its conclusion 2720008≤rank·gain(n) is the integer form of rank·L(n)≥340.001. It also forces n≥2 as required for the mask equality allowance.

The independent dynamic program in exhaustive.py minimizes the required extra scalar budget over all integer assignments of the 64 native units in the deletion proof. Its minimum is 2133 before the group correction of 64, giving the same 22 units of room after 2047 observations. The script also exhausts all quadruples at toy primes 31 and 61 to compare the conditional signed carry laws with direct enumeration. Those small-prime checks audit the counting method only. The field-sized proof uses exact box counts. All 1080 block, local deficit and target combinations are checked at the stated sufficient thresholds.
