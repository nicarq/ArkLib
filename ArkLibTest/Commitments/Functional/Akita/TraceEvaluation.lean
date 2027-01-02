/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Commitments.Functional.Akita.TraceEvaluation

/-!
# Evaluating a packed opening over the field of order five

At packing point one the message $X = ψ(0,1)$ evaluates to one. A zero claim
weight makes the target zero for the same authenticated opening.

Parts of this file were produced with OpenAI Codex.
-/

open Akita Akita.FoldShape ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open VanishingCheck.DigitRange CompPoly

namespace ArkLibTest.TraceEvaluation

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev R := PrimePowTwoRing 5 1
private def X : R := Xpow (primePowTwoModulus 5 1) 1

private abbrev F : FoldShape where
  source := ⟨⟨1, 1, 1, 1, 1, 1, 1, by decide, by decide⟩, 1, 1, 4, 4, .b4, 1⟩
  degree := 1
  rank := 1
  le := by decide

private def scalar (n : ℕ) : F.TraceScalar 5 0 := ⟨(n : R), by simp⟩

private def atPack (t : ℕ) : F.TracePoint 5 0 :=
  ⟨by decide, by decide, 0, 0, rfl, by decide, #v[scalar t], #v[], #v[]⟩

private abbrev pt := atPack 1

private def st : F.Commitments 5 := ⟨fun _ _ _ ↦ 1, fun _ _ ↦ X, fun _ ↦ X⟩

private def x : F.Opening 5 where
  src := ⟨fun _ _ _ ↦ X, fun _ _ _ ↦ X⟩
  factors := fun _ _ ↦ 1
  digits := fun _ ↦ X

private theorem observe_X : pt.observe X = 1 :=
  (pt.trace_eq_iff X 1).mp (by decide +kernel)

private theorem valid : x.Weak st (pt.evaluation (fun _ ↦ 1) 1) 1 1 := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel, ?_⟩,
    ⟨fun _ _ ↦ isUnit_one, by decide +kernel, by decide +kernel⟩,
    ⟨?_, ?_⟩⟩, by decide +kernel, ?_⟩
  · intro p i j l
    apply (residual_eq_zero_iff _ _).mp
    revert p i j l
    decide +kernel
  · change (show PolyMatrix R 1 1 from st.matrix .opening) *ᵥ x.digits = st.v
    decide +kernel
  · intro j l
    apply (residual_eq_zero_iff _ _).mp
    revert j l
    decide +kernel
  · have h : x.evaluation 0 0 = X := by decide +kernel
    have hb : pt.blockWeights 0 = 1 := by decide +kernel
    simp only [Evaluation.scalar, TracePoint.evaluation, dot_eq_sum, Fintype.sum_unique, one_mul]
    change pt.blockWeights 0 * pt.observe (x.evaluation 0 0) = 1
    rw [hb, one_mul, h, observe_X]

private theorem eval_X : (pt.decode (x.src.message 0)).eval pt.point = 1 := by
  have h := valid.trace_eq
  rw [dot_eq_sum, Fintype.sum_unique, one_mul] at h
  exact h

example : ¬ x.Weak st (pt.evaluation (fun _ ↦ 1) 0) 1 1 := by
  intro h
  have he := h.trace_eq
  rw [dot_eq_sum, Fintype.sum_unique, one_mul] at he
  exact (show (1 : F.TraceScalar 5 0) ≠ 0 by decide +kernel) (eval_X.symm.trans he)

example : x.Weak st (pt.evaluation (fun _ ↦ 0) 0) 1 1 := by
  rw [Opening.weak_iff_trace]
  exact ⟨valid.toAuthenticates, valid.partials, by simp [dot_eq_sum]⟩

private def checkRuntime : IO Unit := do
  for t in [:5] do
    let ev := (atPack t).evaluation (fun _ ↦ scalar 1) (scalar 0)
    for a in [:5] do
      for b in [:5] do
        let z : R := a + b * X
        let expected : R := (1 - (t : R)) * a + (t : R) * b
        unless (ev.observe z).val == expected do
          throw <| IO.userError s!"wrong trace for {a} + {b}X at {t}"

end ArkLibTest.TraceEvaluation

/-- Check the scalar observation for every pair of coefficients and every packing point. -/
def main : IO Unit := ArkLibTest.TraceEvaluation.checkRuntime
