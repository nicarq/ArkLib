/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.PackedTrace
public import ArkLib.Commitments.Functional.Akita.TraceLift

/-!
# Packed evaluation in the Akita fold

For one group and one claim in [DBKVBGLZT26], the verifier uses the following data.

1. The split point (65) gives the position weights (66), block weights (95) and
   monomial observations (96)–(97). The caller supplies the map from the fixed
   subring to the verifier field.
2. `Opening.ofPackedFused` takes the public scale θ and the already scaled
   value from tensor reduction. It uses the value directly in (101), with
   batching weight one. For an unscaled claim in (98), `Opening.ofPacked`
   multiplies the claim by θ once.
3. `Opening.weight_ofPacked` gives the weight (99) times θ at each digit.
   `Opening.weight_eq_zero_of_outside` covers the other cells (Appendix C.2).
4. If the table encodes the partials (66) of a given grid, the scalar row
   checks its evaluation. `Plan.holds_ofPacked_iff` combines the fused check with
   the ring equations. `Plan.mem_foldInput_ofPacked_iff` specializes the input
   language to the unscaled claim.

The caller proves the partial identities. Membership alone does not link the
table to a particular grid. The result neither authenticates that grid nor
verifies the preceding tensor reduction. See
[Akita](https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/kb/papers/DBKVBGLZT26.md)
for the correspondence and scope.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
    Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open VanishingCheck.DigitRange.Fusion (Cube)

variable {q κ k s : ℕ} [Fact (Nat.Prime q)] {E : Type} [Field E]
variable (p : Shape) (P : Plan q p E k s)
variable (ρ : PackedPoint q p.a κ p.positions.val p.blocks.val)
variable (ι : PackedScalar q p.a κ →+* E) (scale : E) (hs : scale ≠ 0)
variable (value target : E)
variable (φ : ZMod q →+* E) (m : Fin p.blocks.val → PolyVec (Native q p.a) p.positions.val)
variable (w : Cube k → ZMod q)

/-- Address of a digit of a full-ring coefficient in the partial segment.
The opening block selects consecutive coefficients before digit decomposition. -/
def Shape.partialIndex (i : Fin p.blocks.val) (u : Fin p.opening.depth.val)
    (j : Fin (powTwoCyclotomic (R := ZMod q) p.a).φ.natDegree) : ℕ :=
  p.partialStart + ((i.val * 2 ^ (p.a - p.d) + j.val / 2 ^ p.d) *
    p.opening.depth.val + u.val) * 2 ^ p.d + j.val % 2 ^ p.d

private theorem block_lt (j : Fin (powTwoCyclotomic (R := ZMod q) p.a).φ.natDegree) :
    j.val / 2 ^ p.d < 2 ^ (p.a - p.d) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel p.opening_le,
    ← powTwoCyclotomic_natDegree (R := ZMod q)]
  exact j.isLt

/-- Every partial digit fits before the first inner image. -/
theorem Shape.partialIndex_mem (i : Fin p.blocks.val) (u : Fin p.opening.depth.val)
    (j : Fin (powTwoCyclotomic (R := ZMod q) p.a).φ.natDegree) :
    p.partialIndex i u j ∈ Set.Ico p.partialStart p.innerStart := by
  have pack {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n :=
    (Nat.mul_add_lt_iff_of_lt hb (Nat.zero_lt_of_lt hb)).mpr (.inl ha)
  unfold partialIndex
  rw [Nat.add_assoc]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left
    (pack (pack (pack i.isLt (block_lt p j)) u.isLt) (Nat.mod_lt _ (by positivity))) _⟩

namespace Opening

/-- Use the fused value from tensor reduction directly. The scale multiplies
the scalar weights, so the verifier needs no inverse. -/
def ofPackedFused : Opening q p E where
  block i := ι (ρ.blockWeights i)
  basis j := ι (ρ.observe (Xpow (powTwoCyclotomic p.a) j.val))
  scale := scale
  scale_ne := hs
  value := value

/-- For an unscaled evaluation claim, form the fused value once. -/
def ofPacked : Opening q p E :=
  ofPackedFused p ρ ι scale hs (scale * target)

/-- Evaluating the monomial observations on the coefficients of a ring element gives
its packed observation in the verifier field. -/
theorem traceValue_ofPacked (v : Native q p.a) :
    (ofPackedFused p ρ ι scale hs value).traceValue φ v = ι (ρ.observe v) := by
  have hconst (c : ZMod q) : Rq.constRq (powTwoCyclotomic p.a) c = (c.val : Native q p.a) := by
    change _ = Rq.mk _ (c.val : CompPoly.CPolynomial (ZMod q))
    rw [CompPoly.CPolynomial.natCast_eq_C, ZMod.natCast_zmod_val]
    rfl
  conv_rhs => rw [Rq.eq_sum_constRq_coeff_mul_Xpow v, map_sum, map_sum]
  unfold traceValue
  refine Fintype.sum_equiv (finCongr (powTwoCyclotomic_natDegree (R := ZMod q) p.a)) _ _
    fun j ↦ ?_
  rw [hconst, ← nsmul_eq_mul, map_nsmul, map_nsmul, nsmul_eq_mul, ← map_natCast φ,
    ZMod.natCast_zmod_val, mul_comm]
  rfl

private theorem split_index {a b r t n : ℕ} (hr : r < n) (ht : t < n)
    (he : a * n + r = b * n + t) : a = b ∧ r = t := by
  have heq := congrArg (· / n) he
  rw [Nat.mul_comm a, Nat.mul_comm b, Nat.mul_add_div (Nat.zero_lt_of_lt hr),
    Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, Nat.div_eq_of_lt ht,
    Nat.add_zero, Nat.add_zero] at heq
  subst b
  exact ⟨rfl, Nat.add_left_cancel he⟩

/-- At the cell for a partial digit, the scalar weight is the scaled product of
the block weight, the radix power and the monomial observation. The full coefficient
index splits into an opening block and a coefficient within that block. -/
theorem weight_ofPacked (i : Fin p.blocks.val) (u : Fin p.opening.depth.val)
    (j : Fin (powTwoCyclotomic (R := ZMod q) p.a).φ.natDegree) (x : Cube k)
    (hx : (finFunctionFinEquiv x).val = p.partialIndex i u j) :
    ((ofPackedFused p ρ ι scale hs value).scalar φ).weight x =
      scale * (ι (ρ.blockWeights i) * (p.opening.base : E) ^ u.val *
        ι (ρ.observe (Xpow (powTwoCyclotomic p.a) j.val))) := by
  unfold Shape.partialIndex at hx
  have idx (a : Fin p.blocks.val)
      (b : Fin (powTwoCyclotomic (R := ZMod q) p.a).φ.natDegree)
      (r : Fin p.opening.depth.val) :
      (finFunctionFinEquiv x).val = p.partialStart +
        ((a.val * 2 ^ (p.a - p.d) + b.val / 2 ^ p.d) * p.opening.depth.val + r.val) *
          2 ^ p.d + b.val % 2 ^ p.d ↔ i = a ∧ j = b ∧ u = r := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · rw [hx, add_assoc, add_assoc, Nat.add_left_cancel_iff] at h
      have hw : 0 < 2 ^ p.d := by positivity
      obtain ⟨h₁, hm⟩ := split_index (Nat.mod_lt _ hw) (Nat.mod_lt _ hw) h
      obtain ⟨h₂, hu⟩ := split_index u.isLt r.isLt h₁
      obtain ⟨hi, hd⟩ := split_index (block_lt p j) (block_lt p b) h₂
      refine ⟨Fin.ext hi, Fin.ext ?_, Fin.ext hu⟩
      exact (Nat.div_add_mod j.val (2 ^ p.d)).symm.trans (by rw [hd, hm, Nat.div_add_mod])
    · rintro ⟨rfl, rfl, rfl⟩
      exact hx
  simp only [scalar, Pi.smul_apply, smul_eq_mul, ofPackedFused, partialRead, recompose, cell,
    idx, ite_and]
  simp [apply_ite, mul_left_comm, mul_comm]

/-- The scalar check reads no response, inner-image, quotient or padding cells. -/
theorem weight_eq_zero_of_outside (o : Opening q p E) (x : Cube k)
    (hx : (finFunctionFinEquiv x).val ∉ Set.Ico p.partialStart p.innerStart) :
    (o.scalar φ).weight x = 0 := by
  have zero (i : Fin p.blocks.val)
      (j : Fin (powTwoCyclotomic (R := ZMod q) p.a).φ.natDegree) :
      partialRead p i j x = (0 : ZMod q) := by
    unfold partialRead recompose
    apply Finset.sum_eq_zero
    intro u _
    have hne : (finFunctionFinEquiv x).val ≠ p.partialIndex i u j :=
      fun h ↦ hx (h.symm ▸ p.partialIndex_mem i u j)
    unfold Shape.partialIndex at hne
    rw [cell, ite_eq_right hne, mul_zero]
  simp [scalar, zero]

/-- Given the partial identities, a zero residual tests the scaled evaluation
against the fused value in the verifier field. -/
theorem scalar_ofPackedFused_iff
    (hpartial : ∀ i, read (partialRead p i) w = dot ρ.positionWeights (m i)) :
    ((ofPackedFused p ρ ι scale hs value).scalar φ).residual (φ ∘ w) = 0 ↔
      scale * ι ((ρ.toPackedShape.decode m).eval ρ.point) = value := by
  rw [scalar_iff, Holds, ← ρ.row_eq_eval m, dot_eq_sum, map_sum]
  simp only [traceValue_ofPacked, hpartial, map_mul]
  rfl

/-- For an unscaled claim, the nonzero scale cancels. -/
theorem scalar_ofPacked_iff
    (hpartial : ∀ i, read (partialRead p i) w = dot ρ.positionWeights (m i)) :
    ((ofPacked p ρ ι scale hs target).scalar φ).residual (φ ∘ w) = 0 ↔
      ι ((ρ.toPackedShape.decode m).eval ρ.point) = target := by
  rw [ofPacked, scalar_ofPackedFused_iff p ρ ι scale hs _ φ m w hpartial, mul_right_inj' hs]

end Opening

variable {p}

/-- A plan with the fused opening checks the native ring equations and the scaled
evaluation. The position equality ties the weights in the fold equation to the
same point used for the opening. The caller supplies the partial identities. -/
theorem Plan.holds_ofPacked_iff
    (hopen : P.opening = Opening.ofPackedFused p ρ ι scale hs value)
    (hpos : P.inst.position = ρ.positionWeights)
    (hpartial : ∀ i, read (partialRead p i) w = dot P.inst.position (m i)) :
    P.Holds φ w ↔ P.inst.Holds w ∧
      scale * ι ((ρ.toPackedShape.decode m).eval ρ.point) = value := by
  rw [hpos] at hpartial
  rw [Plan.Holds, hopen, ← Opening.scalar_iff,
    Opening.scalar_ofPackedFused_iff p ρ ι scale hs value φ m w hpartial]

/-- For an embedded table with the specified partials, membership checks the
ring equations and the unscaled claim. The position equality ensures that the
ring equations use the same split point as the evaluation. -/
theorem Plan.mem_foldInput_ofPacked_iff
    (hopen : P.opening = Opening.ofPacked p ρ ι scale hs target)
    (hpos : P.inst.position = ρ.positionWeights)
    (hpartial : ∀ i, read (partialRead p i) w = dot P.inst.position (m i)) :
    ((), φ ∘ w) ∈ P.foldInput φ ↔
      P.inst.Holds w ∧ ι ((ρ.toPackedShape.decode m).eval ρ.point) = target := by
  rw [P.mem_foldInput_iff, P.holds_ofPacked_iff ρ ι scale hs (scale * target) φ m w
    hopen hpos hpartial, mul_right_inj' hs]

end Akita.TraceFold
