/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.TraceFold
public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic
public import ArkLib.ProofSystem.VanishingCheck.DigitRange

/-!
# Digit reads in two branches of an evaluation-trace fold

A pair of siblings may have different response digits. They use the same common
alphabet, so their difference costs at most the alphabet size minus one per digit.
`response_sub_le` sums this bound with the response radix to obtain (78). The
bound uses centered representatives and does not require an injective digit map.

The opening and outer matrices see raw digits in their native dimensions.
`partial_eq` and `inner_eq` lift equality of these inputs back to the full-ring
values used by (103) and (104). For a short slice the proof selects actual columns
using (43)–(44), without reading its zero padding.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §5.5 and Theorem 10.31.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open VanishingCheck.DigitRange
open VanishingCheck.DigitRange.Fusion (Cube)

variable {q k : ℕ} {b : Base} {w v : Cube k → ZMod q}

private theorem representative {x : ZMod q} (h : Balanced b x) :
    ∃ z : ℤ, (z : ZMod q) = x ∧
      -((b.size / 2 : ℕ) : ℤ) ≤ z ∧ z < (b.size / 2 : ℕ) := by
  rcases h with ⟨j, hj, rfl | rfl⟩
  · exact ⟨j, by simp, by omega, by omega⟩
  · exact ⟨-((j : ℤ) + 1), by simp, by omega, by omega⟩

private theorem mixed_difference {b' : Base} {x y : ZMod q}
    (hx : Balanced b x) (hy : Balanced b' y) :
    (x - y).valMinAbs.natAbs ≤ b.size / 2 + b'.size / 2 - 1 := by
  obtain ⟨u, hu, lu, ru⟩ := representative hx
  obtain ⟨v, hv, lv, rv⟩ := representative hy
  exact (valMinAbs_natAbs_le (u - v) (by rw [Int.cast_sub, hu, hv])).trans (by omega)

/-- The two endpoints of the balanced alphabet differ by `b.size - 1`.
This bound also holds after reduction modulo the prime. -/
theorem digit_sub_le {x y : ZMod q} (hx : Balanced b x) (hy : Balanced b y) :
    (x - y).valMinAbs.natAbs ≤ b.size - 1 := by
  exact (mixed_difference hx hy).trans (by omega)

private theorem balanced_cell [Fact (Nat.Prime q)] (hw : ∀ t, Balanced b (w t)) (n : ℕ) :
    Balanced b (dotProduct w (cell q k n)) := by
  by_cases hn : n < 2 ^ k
  · rw [cell_apply w ⟨n, hn⟩]
    exact hw _
  have hz : cell q k n = 0 := by
    funext t
    exact ite_eq_right (ne_of_lt ((finFunctionFinEquiv t).isLt.trans_le (le_of_not_gt hn)))
  rw [hz, dotProduct_zero]
  exact ⟨0, by cases b <;> decide, Or.inl (Nat.cast_zero.symm)⟩

private theorem dot_recompose (w : Cube k → ZMod q) (start width parts : ℕ)
    (enc : Encoding) (i j : ℕ) :
    dotProduct w (recompose q k start width parts enc i j) =
      ∑ u : Fin enc.depth.val, (enc.base : ZMod q) ^ u.val * dotProduct w
        (cell q k (start + ((i * parts + j / width) * enc.depth.val + u.val) * width +
          j % width)) := by
  simp only [dotProduct, recompose, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- The response radix determines the place values. The common alphabet determines
the possible difference at each place. -/
def differenceBound (b : Base) (enc : Encoding) : ℕ :=
  (b.size - 1) * ((enc.base ^ enc.depth.val - 1) / (enc.base - 1))

private theorem recompose_sub_le [Fact (Nat.Prime q)]
    (hw : ∀ t, Balanced b (w t)) (hv : ∀ t, Balanced b (v t))
    (start width parts : ℕ) (enc : Encoding) (i j : ℕ) :
    let r := recompose q k start width parts enc i j
    (dotProduct w r - dotProduct v r).valMinAbs.natAbs ≤ differenceBound b enc := by
  dsimp only
  rw [dot_recompose, dot_recompose, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  apply (valMinAbs_natAbs_sum_le _ _).trans
  rw [differenceBound, ← Nat.geomSum_eq enc.valid, ← Fin.sum_univ_eq_sum_range,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  apply (valMinAbs_natAbs_mul_le _ _).trans
  rw [Nat.mul_comm (b.size - 1)]
  exact Nat.mul_le_mul (by
    simpa using (valMinAbs_natAbs_le ((enc.base : ℤ) ^ u.val)
      (a := (enc.base : ZMod q) ^ u.val) (by simp)))
    (digit_sub_le (balanced_cell hw _) (balanced_cell hv _))

variable [Fact (Nat.Prime q)] {p : Shape}

/-- The response includes all source digits at every position. -/
def response (p : Shape) (w : Cube k → ZMod q) (j : Fin p.mA) : Native q p.a :=
  read (responseRead p j) w

/-- Equation (78) bounds the difference of two accepted responses. No shortness
condition on the unscaled source block is needed. -/
theorem response_sub_le (p : Shape) (hw : ∀ t, Balanced b (w t)) (hv : ∀ t, Balanced b (v t)) :
    vecLInftyNorm (powTwoCyclotomic p.a) (response p w - response p v) ≤
      differenceBound b p.response := by
  refine Finset.sup_le fun j _ ↦ Finset.sup_le fun l hl ↦ ?_
  let u : Fin (powTwoCyclotomic (R := ZMod q) p.a).φ.natDegree := ⟨l, Finset.mem_range.mp hl⟩
  change ((Rq.coeffHom (powTwoCyclotomic p.a) u.val)
    (response p w j - response p v j)).valMinAbs.natAbs ≤ _
  rw [map_sub, Rq.coeffHom_apply, Rq.coeffHom_apply, response, response,
    coeff_read, coeff_read]
  exact recompose_sub_le hw hv 0 (2 ^ p.a) 1 p.response j.val u.val

/-- Raw native columns of the shared opening matrix. -/
def partialDigits (p : Shape) (w : Cube k → ZMod q) (j : Fin p.mD) : Native q p.d :=
  read (openingRead p j) w

/-- Raw native columns of one outer slice, including its zero columns. -/
def innerDigits (p : Shape) (w : Cube k → ZMod q) (s : Fin p.slices) (j : Fin p.mB) :
    Native q p.b :=
  read (outerRead p s j) w

/-- The coefficient alphabet on one native input to a commitment matrix. -/
def InAlphabet (b : Base) {n e : ℕ} (z : Fin n → Native q e) : Prop :=
  ∀ i j, j < (powTwoCyclotomic (R := ZMod q) e).φ.natDegree →
    Balanced b ((z i).val.coeff j)

/-- For two balanced alphabets each endpoint contributes half its size.
The positive endpoints are excluded, so the diameter loses one. -/
theorem InAlphabet.sub_le_mixed {b' : Base} {n e : ℕ} {z z' : Fin n → Native q e}
    (hz : InAlphabet b z) (hz' : InAlphabet b' z') :
    vecLInftyNorm (powTwoCyclotomic e) (z - z') ≤ b.size / 2 + b'.size / 2 - 1 := by
  refine Finset.sup_le fun i _ ↦ Finset.sup_le fun j hj ↦ ?_
  change ((Rq.coeffHom (powTwoCyclotomic e) j) (z i - z' i)).valMinAbs.natAbs ≤ _
  rw [map_sub]
  exact mixed_difference (hz i j (Finset.mem_range.mp hj)) (hz' i j (Finset.mem_range.mp hj))

/-- A common alphabet bounds even a disagreement of two raw inputs, with no
radix powers since the matrix reads the digits directly. -/
theorem InAlphabet.sub_le {n e : ℕ} {z z' : Fin n → Native q e}
    (hz : InAlphabet b z) (hz' : InAlphabet b z') :
    vecLInftyNorm (powTwoCyclotomic e) (z - z') ≤ b.size - 1 := by
  exact (hz.sub_le_mixed hz').trans (by omega)

/-- The opening matrix reads only certified digits. -/
theorem partialDigits_mem (p : Shape) (hw : ∀ t, Balanced b (w t)) :
    InAlphabet b (partialDigits p w) := by
  intro j l hl
  rw [partialDigits, coeff_read _ _ ⟨l, hl⟩]
  exact balanced_cell hw _

/-- The outer matrix reads certified digits or zero padding in a short slice. -/
theorem innerDigits_mem (p : Shape) (hw : ∀ t, Balanced b (w t)) (s : Fin p.slices) :
    InAlphabet b (innerDigits p w s) := by
  intro j l hl
  rw [innerDigits, coeff_read _ _ ⟨l, hl⟩]
  unfold outerRead
  split
  · exact balanced_cell hw _
  · change Balanced b (dotProduct w 0)
    rw [dotProduct_zero]
    exact ⟨0, by cases b <;> decide, Or.inl Nat.cast_zero.symm⟩

private theorem packed_lt {i n j m : ℕ} (hi : i < n) (hj : j < m) : i * m + j < n * m := by
  have h := Nat.mul_le_mul_right m hi
  rw [Nat.succ_mul] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left hj _) h

private theorem parts_lt {a d l : ℕ} (hd : d ≤ a) (hl : l < 2 ^ a) :
    l / 2 ^ d < 2 ^ (a - d) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hd]
  exact hl

private theorem of_coefficients {e k' : ℕ} {v : Cube k' → ZMod q}
    {C : Column q k e} {C' : Column q k' e}
    (h : ∀ l, dotProduct w (C l) = dotProduct v (C' l)) : read C w = read C' v := by
  simp only [read, RingSwitching.Lift.Batching.readRq, h]

/-- Agreement on the raw opening path gives agreement on every full-ring partial. -/
theorem partial_eq (h : partialDigits p w = partialDigits p v) (i : Fin p.blocks.val) :
    read (partialRead p i) w = read (partialRead p i) v := by
  apply of_coefficients
  intro l
  rw [partialRead, dot_recompose, dot_recompose]
  apply Finset.sum_congr rfl
  intro u _
  have hl := l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.a)
  let j : Fin p.mD := ⟨_, packed_lt (packed_lt i.isLt (parts_lt p.opening_le hl)) u.isLt⟩
  let r : Fin (powTwoCyclotomic (R := ZMod q) p.d).φ.natDegree :=
    ⟨l.val % 2 ^ p.d, by
      rw [powTwoCyclotomic_natDegree (R := ZMod q) p.d]
      exact Nat.mod_lt _ (by positivity)⟩
  have he := congrArg (fun z : Native q p.d ↦ z.val.coeff r.val) (congrFun h j)
  simp only [partialDigits, coeff_read] at he
  exact congrArg (_ * ·) he

/-- The native columns determine the inner image even when the two tables
use different numbers of variables. The local index depends only on the slice. -/
theorem inner_eq_of_slices {k' : ℕ} {v : Cube k' → ZMod q}
    (h : innerDigits p w = innerDigits p v) (r : Fin p.nA.val)
    (i : Fin p.blocks.val) : read (innerRead p r i) w = read (innerRead p r i) v := by
  obtain ⟨s, ⟨hlo, hhi⟩, _⟩ := unique_slice p i
  apply of_coefficients
  intro l
  simp only [innerRead, dot_recompose]
  apply Finset.sum_congr rfl
  intro u _
  have hl := l.isLt.trans_eq (powTwoCyclotomic_natDegree (R := ZMod q) p.a)
  let c : Fin p.perBlock := ⟨_, packed_lt (packed_lt r.isLt (parts_lt p.outer_le hl)) u.isLt⟩
  obtain ⟨j, hj, hcol⟩ := outerRead_block (q := q) (k := k) p s i hlo hhi c
  obtain ⟨j', hj', hcol'⟩ := outerRead_block (q := q) (k := k') p s i hlo hhi c
  have heq : j' = j := Fin.ext (hj'.trans hj.symm)
  subst j'
  let t : Fin (powTwoCyclotomic (R := ZMod q) p.b).φ.natDegree :=
    ⟨l.val % 2 ^ p.b, by
      rw [powTwoCyclotomic_natDegree (R := ZMod q) p.b]
      exact Nat.mod_lt _ (by positivity)⟩
  have he := congrArg (fun z : Native q p.b ↦ z.val.coeff t.val) (congrFun (congrFun h s) j)
  simp only [innerDigits, coeff_read, hcol, hcol'] at he
  have ha : i.val * p.perBlock + c.val =
      ((i.val * p.nA.val + r.val) * 2 ^ (p.a - p.b) + l.val / 2 ^ p.b) *
        p.opening.depth.val + u.val := by
    simp only [c, Shape.perBlock, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [ha] at he
  exact congrArg (_ * ·) he

/-- Agreement on all raw outer slices gives agreement on every full-ring inner
image. The selected column belongs to the unique slice containing the block. -/
theorem inner_eq (h : innerDigits p w = innerDigits p v) (r : Fin p.nA.val)
    (i : Fin p.blocks.val) : read (innerRead p r i) w = read (innerRead p r i) v :=
  inner_eq_of_slices h r i

end Akita.TraceFold
