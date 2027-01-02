/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.TraceLift

/-!
# Extending the main fold table by its quotient digits

The main prefix in (75) supplies every input to the unlifted fold. The quotient
segments in (76) follow it without overlap. `Instance.atTable_eq` and
`Plan.holds_iff_of_samePrefix` show that changing the suffix preserves those inputs
and the scalar equation. `Plan.exists_complete` supplies an extension that passes
all row challenges. `Plan.exists_balanced_complete` also puts every digit in the
common alphabet of §6.1 and zeros the trailing padding of Appendix L.2.
Each row can use its own radix and digit count.

## From the prefix to the range check

1. For a coefficient x, `Encoding.decomposition` chooses x or x − q by the
   cutoff of §3.3. It shifts that integer into the unsigned interval of the
   row, splits it into digits and subtracts half the radix from each digit.
   Reducing the shifted integer modulo q before splitting can give different
   digits. For example, at q = 5 with two base-four digits, the integer shift
   sends zero to 10, so the balanced digits are both zero.
2. `Plan.exists_balanced_complete` fills the quotient segments (348) without
   changing the main prefix. Each radix must fit the common range alphabet
   and each digit count must suffice for the whole field. The paper uses
   powers of two. Here the shift uses the floor of half the radix, which
   also handles odd radices.
3. `Plan.exists_mem_combinedInput` gives one extension before either public draw.
   For every pair of challenges, the resulting row (123) and table meet the
   input of `Fusion.combined_perfectlyComplete`. This is the input condition for
   `Fusion.lifted_perfectlyComplete`, which includes the initial challenge pair.
   The selected binary checks must already hold in the main prefix.

These are sufficient conditions on a supplied plan. The digit decomposition
is executable. The table extension is an existence proof. Schedule admission,
sampling and checking the final evaluation against a commitment remain separate.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §§3.3, 5.5, 6.1, 7.2–7.4 and Appendix L.2.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open RingSwitching.Lift RingSwitching.Lift.Batching
open VanishingCheck.DigitRange.Fusion (Cube)

variable {q : ℕ} [Fact (Nat.Prime q)] {k s : ℕ} {p : Shape} {E : Type} [Field E]

private theorem packed_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n := by
  have h := Nat.mul_le_mul_right n ha
  rw [Nat.succ_mul] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left hb _) h

private theorem cell_zero {i : ℕ} {x : Cube k} (hi : i < (finFunctionFinEquiv x).val) :
    cell q k i x = 0 := ite_eq_right (ne_of_gt hi)

private theorem recompose_zero (enc : Encoding) {start i n a d j : ℕ} {x : Cube k}
    (hi : i < n) (hd : d ≤ a) (hj : j < 2 ^ a)
    (hx : start + n * 2 ^ (a - d) * enc.depth.val * 2 ^ d ≤ (finFunctionFinEquiv x).val) :
    recompose q k start (2 ^ d) (2 ^ (a - d)) enc i j x = 0 := by
  have hp : 0 < 2 ^ d := by positivity
  have hdiv : j / 2 ^ d < 2 ^ (a - d) := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_add, Nat.sub_add_cancel hd]
    exact hj
  apply Finset.sum_eq_zero
  intro u _
  rw [cell_zero (lt_of_lt_of_le ?_ hx), mul_zero]
  rw [Nat.add_assoc]
  exact Nat.add_lt_add_left (packed_lt (packed_lt (packed_lt hi hdiv) u.isLt)
    (Nat.mod_lt j hp)) _

private def InPrefix (p : Shape) {e : ℕ} (v : Column q k e) : Prop :=
  ∀ j x, p.quotientStart ≤ (finFunctionFinEquiv x).val → v j x = 0

private theorem response_prefix (j : Fin p.mA) :
    InPrefix p (responseRead (q := q) (k := k) p j) := by
  intro l t ht
  have hl := l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.a)
  have h : p.partialStart ≤ p.quotientStart :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have he := recompose_zero (q := q) p.response j.isLt (le_refl p.a) hl (x := t) (start := 0)
  simpa only [Nat.sub_self, pow_zero, Nat.mul_one, Nat.zero_add, responseRead] using
    he (by simpa only [Nat.sub_self, pow_zero, Nat.mul_one, Nat.zero_add, Shape.partialStart] using
      h.trans ht)

private theorem partial_prefix (i : Fin p.blocks.val) :
    InPrefix p (partialRead (q := q) (k := k) p i) := by
  intro l t ht
  exact recompose_zero p.opening i.isLt p.opening_le
    (l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.a))
    ((Nat.le_add_right p.innerStart _).trans ht)

private theorem inner_prefix (r : Fin p.nA.val) (i : Fin p.blocks.val) :
    InPrefix p (innerRead (q := q) (k := k) p r i) := by
  intro l t ht
  apply recompose_zero p.opening (packed_lt i.isLt r.isLt) p.outer_le
    (l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.a))
  simpa only [Shape.quotientStart, Shape.perBlock, Nat.mul_assoc] using ht

private theorem opening_prefix (j : Fin p.mD) :
    InPrefix p (openingRead (q := q) (k := k) p j) := by
  intro l t ht
  apply cell_zero
  rw [Nat.add_assoc]
  have hl := l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.d)
  exact lt_of_lt_of_le (Nat.add_lt_add_left (packed_lt j.isLt hl) p.partialStart)
    ((Nat.le_add_right p.innerStart _).trans ht)

private theorem outer_prefix (s : Fin p.slices) (j : Fin p.mB) :
    InPrefix p (outerRead (q := q) (k := k) p s j) := by
  unfold outerRead
  dsimp only
  split
  · rename_i hi
    intro l t ht
    have hm : StrictMono (boundary p) := strictMono_nat_of_lt_succ (boundary_lt p)
    have h := hi.trans_le ((hm.monotone s.isLt).trans_eq (boundary_end p))
    have hl := l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.b)
    have hp : 0 < p.perBlock := by unfold Shape.perBlock; positivity
    apply cell_zero
    rw [Nat.add_assoc]
    exact lt_of_lt_of_le (Nat.add_lt_add_left
      (packed_lt (packed_lt h (Nat.mod_lt j.val hp)) hl) p.innerStart) ht
  · exact fun _ _ _ ↦ rfl

private def UsesPrefix (p : Shape) (r : Equation q k) : Prop :=
  ∀ j, InPrefix p (r.columns j)

private theorem equations_prefix (x : Instance q p) :
    ∀ i, UsesPrefix p (x.equations (k := k) i) := by
  simp only [Shape.ringCount, Instance.equations, Fin.forall_fin_add, Fin.append_left,
    Fin.append_right]
  simp only [UsesPrefix, Equation.balance, Equation.linear, Fin.forall_fin_add, Fin.append_left,
    Fin.append_right, response_prefix, partial_prefix,
    inner_prefix, outer_prefix, opening_prefix, implies_true, and_self]

variable {w w' : Cube k → ZMod q}

/-- Two tables agree on the response, partial and inner-image segments. -/
def SamePrefix (p : Shape) (w w' : Cube k → ZMod q) : Prop :=
  ∀ t, (finFunctionFinEquiv t).val < p.quotientStart → w t = w' t

private theorem read_eq {e : ℕ} {v : Column q k e}
    (h : SamePrefix p w w') (hv : InPrefix p v) : read v w = read v w' := by
  have hd (j) : dotProduct w (v j) = dotProduct w' (v j) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : (finFunctionFinEquiv t).val < p.quotientStart
    · rw [h t ht]
    · rw [hv j t (le_of_not_gt ht), mul_zero, mul_zero]
  simp only [read, readRq, hd]

/-- Replacing the suffix preserves all native ring equations, including their inputs. -/
theorem Instance.atTable_eq (x : Instance q p) (h : SamePrefix p w w') (i : Fin p.ringCount) :
    (x.equations i).atTable w = (x.equations i).atTable w' := by
  have hz := funext fun j ↦ read_eq h (equations_prefix x i j)
  unfold Equation.atTable
  rw [hz]

namespace Plan

variable (P : Plan q p E k s)

/-- The unlifted fold is independent of the quotient segments and trailing padding. -/
theorem holds_iff_of_samePrefix (φ : ZMod q →+* E) (h : SamePrefix p w w') :
    P.Holds φ w ↔ P.Holds φ w' := by
  simp only [Holds, ← Instance.equations_iff, P.inst.atTable_eq h, Opening.Holds,
    fun i ↦ read_eq h (partial_prefix i)]

private abbrev Site (p : Shape) (Q : Fin p.ringCount → Encoding) :=
  (i : Fin p.ringCount) × Fin (Q i).depth.val × Fin (2 ^ p.exponent i)

private def address (z : Site p P.quotient) : Cube k :=
  finFunctionFinEquiv.symm ⟨_, P.quotient_lt z.1 z.2.1 z.2.2⟩

private theorem address_val (z : Site p P.quotient) :
    (finFunctionFinEquiv (P.address z)).val =
      p.quotientOffset P.quotient z.1.val + z.2.1.val * 2 ^ p.exponent z.1 + z.2.2.val := by
  rw [address, Equiv.apply_symm_apply]

private theorem address_lt {z z' : Site p P.quotient} (h : z.1 < z'.1) :
    (finFunctionFinEquiv (P.address z)).val < (finFunctionFinEquiv (P.address z')).val := by
  have ho := p.quotientOffset_mono P.quotient (show z.1.val + 1 ≤ z'.1.val from h)
  rw [Shape.quotientOffset_succ] at ho
  rw [address_val, address_val, Nat.add_assoc]
  have hlt := Nat.add_lt_add_left (packed_lt z.2.1.isLt z.2.2.isLt)
    (p.quotientOffset P.quotient z.1.val)
  exact (hlt.trans_le ho).trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem address_injective : Function.Injective P.address := by
  intro z z' he
  have hi : z.1 = z'.1 := by
    rcases lt_trichotomy z.1 z'.1 with h | h | h
    · exact False.elim ((P.address_lt h).ne (congrArg (fun x ↦ (finFunctionFinEquiv x).val) he))
    · exact h
    · exact False.elim ((P.address_lt h).ne
        (congrArg (fun x ↦ (finFunctionFinEquiv x).val) he.symm))
  rcases z with ⟨i, u, j⟩
  rcases z' with ⟨i', u', j'⟩
  change i = i' at hi
  subst i'
  have ha := congrArg (fun x ↦ (finFunctionFinEquiv x).val) he
  simp only [address_val, Nat.add_assoc, Nat.add_left_cancel_iff] at ha
  have hu : u = u' := by
    rcases lt_trichotomy u u' with h | h | h
    · exact False.elim ((packed_lt h j.isLt).not_ge (ha.symm ▸ Nat.le_add_right _ j'.val))
    · exact h
    · exact False.elim ((packed_lt h j'.isLt).not_ge (ha ▸ Nat.le_add_right _ j.val))
  subst u'
  rw [Nat.add_left_cancel_iff] at ha
  rw [Fin.ext ha]

open ArkLib.Lattices.Ajtai

private theorem exists_honest_of_digits (w : Cube k → ZMod q)
    (D : ∀ i, DigitDecomposition ((P.quotient i).base : ZMod q) (P.quotient i).depth.val)
    (A : ZMod q → Prop) (hz : A 0)
    (hw : ∀ t, (finFunctionFinEquiv t).val < p.quotientStart → A (w t))
    (hdigit : ∀ i c u, A ((D i).digit c u)) :
    ∃ w', SamePrefix p w w' ∧ P.Honest w' ∧ (∀ t, A (w' t)) ∧
      ∀ t, p.quotientOffset P.quotient p.ringCount ≤ (finFunctionFinEquiv t).val → w' t = 0 := by
  let val := fun z : Site p P.quotient ↦
    (D z.1).digit (((P.inst.equations z.1).atTable w).honestQuotient.coeff z.2.2.val) z.2.1
  let fallback := fun t ↦ if (finFunctionFinEquiv t).val < p.quotientStart then w t else 0
  let w' := Function.extend P.address val fallback
  have h : SamePrefix p w w' := by
    intro t ht
    change w t = Function.extend P.address val fallback t
    rw [Function.extend_apply' val fallback t ?_]
    · exact (ite_eq_left ht).symm
    rintro ⟨z, rfl⟩
    rw [address_val] at ht
    unfold Shape.quotientOffset at ht
    omega
  refine ⟨w', h, ?_, ?alphabet, ?padding⟩
  case alphabet =>
    intro t
    by_cases ht : ∃ z, P.address z = t
    · obtain ⟨z, rfl⟩ := ht
      rw [show w' (P.address z) = val z from P.address_injective.extend_apply val fallback z]
      exact hdigit _ _ _
    change A (Function.extend P.address val fallback t)
    rw [Function.extend_apply' val fallback t ht]
    unfold fallback
    split
    · exact hw _ ‹_›
    · exact hz
  case padding =>
    intro t ht
    unfold w' fallback
    rw [Function.extend_apply' _ _ _ ?_]
    · exact ite_eq_right (not_lt_of_ge ((Nat.le_add_right _ _).trans ht))
    rintro ⟨z, rfl⟩
    have h := (p.quotientOffset_mono P.quotient z.1.isLt).trans ht
    rw [Shape.quotientOffset_succ, address_val, Nat.add_assoc] at h
    exact (Nat.add_lt_add_left (packed_lt z.2.1.isLt z.2.2.isLt) _).not_ge h
  intro i
  rw [← P.inst.atTable_eq h i]
  refine decode_eq ?_ ?_
  · let r := (P.inst.equations i).atTable w
    change r.honestQuotient.natDegree < r.degree
    rw [RingRow.degree, CompPoly.CPolynomial.natDegree_toPoly]
    exact (r.P.natDegree_quotient_le r.M r.z r.y r.i).trans_lt
      (Nat.sub_lt r.P.natDegree_modulus_pos (by decide))
  intro j
  have hj : j.val < 2 ^ p.exponent i := by
    rw [← P.inst.equations_exponent (k := k) i]
    exact j.isLt.trans_eq (powTwoCyclotomic_natDegree _)
  let t := fun u : Fin (P.quotient i).depth.val ↦
    (⟨i, u, ⟨j.val, hj⟩⟩ : Site p P.quotient)
  have hd (u) :
      w' ⬝ᵥ cell q k (p.quotientOffset P.quotient i.val + u.val * 2 ^ p.exponent i + j.val) =
        val (t u) := by
    rw [cell_apply w' ⟨_, P.quotient_lt i u ⟨j.val, hj⟩⟩]
    exact P.address_injective.extend_apply val fallback (t u)
  have hs (u : Fin (P.quotient i).depth.val) :
      (∑ x, w' x * (((P.quotient i).base : ZMod q) ^ u.val *
        cell q k (p.quotientOffset P.quotient i.val + u.val * 2 ^ p.exponent i + j.val) x)) =
        ((P.quotient i).base : ZMod q) ^ u.val * val (t u) := by
    rw [← hd]
    simp only [dotProduct, Finset.mul_sum, mul_left_comm]
  simp only [dotProduct, Instance.quotientRead, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hs]
  exact (D i).reconstruct (((P.inst.equations i).atTable w).honestQuotient.coeff j.val)

/-- Without a capacity assumption, store the whole coefficient in the first digit. -/
private def lowDigit (enc : Encoding) :
    DigitDecomposition (enc.base : ZMod q) enc.depth.val where
  digit x u := if u.val = 0 then x else 0
  reconstruct x := by
    let z : Fin enc.depth.val := ⟨0, enc.depth.pos⟩
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp [z]
    · intro u _ hu
      have hn : u.val ≠ 0 := fun he ↦ hu (Fin.ext he)
      simp only [ite_eq_right hn, mul_zero]

/-- Any main prefix extends to a field table with honest quotients. Put the coefficient
in the lowest digit and zero the higher digits. This shows that the addresses suffice.
It gives no bound on those digits for the subsequent range check. -/
theorem exists_honest (w : Cube k → ZMod q) :
    ∃ w', SamePrefix p w w' ∧ P.Honest w' := by
  obtain ⟨w', hp, hh, _⟩ := P.exists_honest_of_digits w (fun i ↦ lowDigit (P.quotient i))
    (fun _ ↦ True) trivial (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
  exact ⟨w', hp, hh⟩

/-- A true unlifted fold extends to one field table passing every batch, chosen
before either challenge. The digit alphabet is a separate requirement. -/
theorem exists_complete (φ : ZMod q →+* E) (h : P.Holds φ w) :
    ∃ w', SamePrefix p w w' ∧ P.Honest w' ∧ ∀ a τ,
      (batch (P.rows φ a) τ).residual (φ ∘ w') = 0 := by
  obtain ⟨w', hp, hq⟩ := P.exists_honest w
  have hr := P.rows_complete φ ((P.holds_iff_of_samePrefix φ hp).mp h) hq
  exact ⟨w', hp, hq, fun a τ ↦ sub_eq_zero.mpr (row_batch _ τ (hr a))⟩

end Plan

open ArkLib.Lattices.Ajtai
open VanishingCheck.DigitRange (Base Balanced)
open VanishingCheck.DigitRange.Fusion (combinedInput)

namespace Encoding

variable {q : ℕ} [NeZero q]

/-- Shift the residue representative by the magnitude of the lowest encodable
integer. For `1 < b` and `q ≤ b ^ d`, the result lies in `[0, b ^ d)`. -/
private def shiftedRepresentative (b d : ℕ) (x : ZMod q) : ℕ :=
  let m := b / 2 * digitOnesValue b d
  if x.val ≤ min (balancedDigitCapacity b d) (q / 2) then m + x.val else m + x.val - q

private theorem shiftedRepresentative_spec (b d : ℕ) (hb : 1 < b) (cover : q ≤ b ^ d) (x : ZMod q) :
    shiftedRepresentative b d x < b ^ d ∧
      (shiftedRepresentative b d x : ZMod q) = ↑(b / 2 * digitOnesValue b d) + x := by
  have hsum : balancedDigitCapacity b d + b / 2 * digitOnesValue b d + 1 = b ^ d := by
    rw [balancedDigitCapacity, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    exact pred_mul_digitOnesValue_succ b d hb.le
  have hle : balancedDigitCapacity b d ≤ b / 2 * digitOnesValue b d :=
    Nat.mul_le_mul_right _ (by omega)
  have hx := x.val_lt
  unfold shiftedRepresentative
  dsimp only
  split
  · exact ⟨by omega, by rw [Nat.cast_add, ZMod.natCast_zmod_val]⟩
  · refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero, Nat.cast_add, ZMod.natCast_zmod_val]

private theorem sum_unsigned_digits (b d n : ℕ) (hn : n < b ^ d) :
    ∑ u ∈ Finset.range d, b ^ u * (n / b ^ u % b) = n := by
  induction d generalizing n with
  | zero =>
    simp at hn
    simp [hn]
  | succ d ih =>
    rw [pow_succ] at hn
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.div_one]
    simp_rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_assoc, ← Finset.mul_sum]
    rw [ih _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm])), add_comm, Nat.mod_add_div]

/-- Encode every residue at the given radix and depth, least significant digit first.
Choose the integer representative before splitting so the asymmetric interval fits. -/
@[no_expose] def decomposition (enc : Encoding) (cover : q ≤ enc.base ^ enc.depth.val) :
    DigitDecomposition (enc.base : ZMod q) enc.depth.val where
  digit x u := ↑(shiftedRepresentative enc.base enc.depth.val x / enc.base ^ u.val % enc.base) -
    ↑(enc.base / 2)
  reconstruct x := by
    obtain ⟨hn, hx⟩ := shiftedRepresentative_spec _ _ enc.valid cover x
    let n := shiftedRepresentative enc.base enc.depth.val x
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (enc.base : ZMod q) ^ i *
      (↑(n / enc.base ^ i % enc.base) - ↑(enc.base / 2))) enc.depth.val]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [sub_eq_iff_eq_add, add_comm, mul_comm]
    unfold digitOnesValue at hx
    rw [← sum_unsigned_digits _ _ _ hn] at hx
    push_cast at hx
    exact hx

/-- A common alphabet containing the radix interval covers each digit.
Field coverage is the premise for using the full-field decomposition. -/
theorem digit_balanced (enc : Encoding) {b : Base}
    (hbase : enc.base ≤ b.size) (cover : q ≤ enc.base ^ enc.depth.val)
    (x : ZMod q) (e : Fin enc.depth.val) :
    Balanced b ((enc.decomposition cover).digit x e) := by
  let u := shiftedRepresentative enc.base enc.depth.val x / enc.base ^ e.val % enc.base
  have hu : u < enc.base := Nat.mod_lt _ (Nat.zero_lt_of_lt enc.valid)
  change Balanced b ((u : ZMod q) - ↑(enc.base / 2))
  have heven : b.size % 2 = 0 := by cases b <;> rfl
  rcases le_or_gt (enc.base / 2) u with h | h
  · exact ⟨u - enc.base / 2, by omega, Or.inl (Nat.cast_sub h).symm⟩
  · refine ⟨enc.base / 2 - u - 1, by omega, Or.inr ?_⟩
    rw [← Nat.cast_succ, show (enc.base / 2 - u - 1).succ = enc.base / 2 - u by omega,
      Nat.cast_sub h.le, neg_sub]

end Encoding

namespace Plan

variable (P : Plan q p E k s)

/-- A true fold with a balanced prefix admits one table for all point and
batching challenges. The radix bound puts quotient digits in the common
alphabet. The depth bound suffices to encode every field element, even if a
particular quotient fits in fewer digits. Unused cells after the last quotient
are zero regardless of the input suffix. -/
theorem exists_balanced_complete (φ : ZMod q →+* E) (b : Base) (h : P.Holds φ w)
    (hw : ∀ t, (finFunctionFinEquiv t).val < p.quotientStart → Balanced b (w t))
    (hb : ∀ i, (P.quotient i).base ≤ b.size)
    (hq : ∀ i, q ≤ (P.quotient i).base ^ (P.quotient i).depth.val) :
    ∃ w', SamePrefix p w w' ∧ P.Honest w' ∧ (∀ t, Balanced b (w' t)) ∧
      (∀ t, p.quotientOffset P.quotient p.ringCount ≤ (finFunctionFinEquiv t).val → w' t = 0) ∧
      ∀ a τ, (batch (P.rows φ a) τ).residual (φ ∘ w') = 0 := by
  let D := fun i ↦ (P.quotient i).decomposition (hq i)
  have hz : Balanced b (0 : ZMod q) :=
    ⟨0, by cases b <;> decide, Or.inl Nat.cast_zero.symm⟩
  obtain ⟨w', hp, hh, hd, hpad⟩ := P.exists_honest_of_digits w D (Balanced b) hz hw
    (fun i ↦ Encoding.digit_balanced _ (hb i) (hq i))
  have rows := P.rows_complete φ ((P.holds_iff_of_samePrefix φ hp).mp h) hh
  exact ⟨w', hp, hh, hd, hpad, fun a τ ↦ sub_eq_zero.mpr (row_batch _ τ (rows a))⟩

/-- One completion meets the combined protocol's input condition at every pair of
challenges. The radix and depth bounds suffice for all residues. The binary
support stays in the prefix so completion preserves its selected digits.
Use empty support when the plan has no binary positions. -/
theorem exists_mem_combinedInput (φ : ZMod q →+* E) (b : Base) (I : Finset (Cube k))
    (h : P.Holds φ w)
    (hw : ∀ t, (finFunctionFinEquiv t).val < p.quotientStart → Balanced b (w t))
    (hb : ∀ i, (P.quotient i).base ≤ b.size)
    (hq : ∀ i, q ≤ (P.quotient i).base ^ (P.quotient i).depth.val)
    (hi : ∀ t ∈ I, (finFunctionFinEquiv t).val < p.quotientStart)
    (hbin : ∀ t ∈ I, w t = -1 ∨ w t = 0) :
    ∃ w', SamePrefix p w w' ∧ P.Honest w' ∧
      (∀ t, p.quotientOffset P.quotient p.ringCount ≤ (finFunctionFinEquiv t).val → w' t = 0) ∧
      ∀ a τ, let z := batch (P.rows φ a) τ
             ((), φ ∘ w') ∈ combinedInput z.weight I z.target b := by
  obtain ⟨w', hp, hh, hd, hz, hr⟩ := P.exists_balanced_complete φ b h hw hb hq
  refine ⟨w', hp, hh, hz, fun a τ ↦ ⟨?_, sub_eq_zero.mp (hr a τ), ?_⟩⟩
  · intro x
    exact (Balanced.map_iff b φ φ.injective (w' x)).mpr (hd x)
  · intro x hx
    change φ (w' x) = -1 ∨ φ (w' x) = 0
    rw [← hp x (hi x hx)]
    rcases hbin x hx with hneg | hz
    · left
      rw [hneg, map_neg, map_one]
    · right
      rw [hz, map_zero]

end Plan
end Akita.TraceFold
