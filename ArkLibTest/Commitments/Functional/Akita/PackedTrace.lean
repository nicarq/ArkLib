/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Commitments.Functional.Akita.PackedTrace

/-!
# Evaluating a padded packed table over the field of order five

In the padded table the selected coordinate has index $1 + 2(0 + 2·2) = 9$.
Index 13 lies in the absent fourth block.

In degree four, $u = Y - Y^3$ has $u^2 = 2$. At packing point $u$, the
message $uY^2 = ψ(0,u)$ evaluates to two.

Parts of this file were produced with OpenAI Codex.
-/

open Akita ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus CompPoly

namespace ArkLibTest.PackedTrace

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev R := PrimePowTwoRing 5 1
private def X : R := Xpow (primePowTwoModulus 5 1) 1

private def scalar (n : ℕ) : PackedScalar 5 0 1 := ⟨(n : R), by simp⟩

private def padded : PackedPoint 5 0 1 2 3 :=
  ⟨by decide, by decide, 1, 2, rfl, by decide, #v[scalar 1], #v[scalar 0], #v[scalar 0, scalar 1]⟩

private def msg : Fin 3 → PolyVec R 2 := fun i j ↦ if i = 2 ∧ j = 0 then X else 0

example : (padded.decode msg).get 9 = 1 := by
  have h := padded.decode_get msg 2 0 (1 : Fin 2)
  have hv : (psiLinearEquiv 5 1 0 padded.h2 padded.hk).symm X = ![0, 1] := by
    rw [LinearEquiv.symm_apply_eq]
    decide +kernel
  exact h.trans (congrFun hv (1 : Fin 2))

example : (padded.decode msg).get 13 = 0 :=
  padded.decode_padding msg 3 1 (by decide)

example : (padded.decode msg).eval padded.point = 1 := by
  have hb : padded.blockWeights = ![0, 0, 1] := by
    funext i
    fin_cases i <;> decide +kernel
  have hx : dot padded.positionWeights (msg 2) = X := by decide +kernel
  have ho : padded.observe X = 1 := (padded.trace_eq_iff X 1).mp (by decide +kernel)
  rw [← padded.row_eq_eval, hb, dot_eq_sum, Fin.sum_univ_three]
  simp [hx, ho]

example : scaledTrace 1 0 X X = 2 := by decide +kernel
example : scaledTrace 1 0 1 X = 0 := by decide +kernel

private def Y : PrimePowTwoRing 5 2 := Xpow (primePowTwoModulus 5 2) 1

example : scaledTrace 2 1 ((Y - Y ^ 3) * Y ^ 2) (Y ^ 2) = 2 * (Y - Y ^ 3) := by decide +kernel

private def offCube : PackedPoint 5 0 2 1 1 :=
  ⟨by decide, by decide, 0, 0, rfl, by decide, #v[⟨2, by simp⟩, ⟨3, by simp⟩], #v[], #v[]⟩

private def u : PackedScalar 5 1 2 :=
  ⟨Y - Y ^ 3, by rw [mem_fixedSubring_iff]; decide +kernel⟩

private def quadratic : PackedPoint 5 1 2 1 1 :=
  ⟨by decide, by decide, 0, 0, rfl, by decide, #v[u], #v[], #v[]⟩

private def packed : PrimePowTwoRing 5 2 := u.val * Y ^ 2

example : (quadratic.decode (fun _ _ ↦ packed)).get 1 = u := by
  have h := quadratic.decode_get (fun _ _ ↦ packed) 0 0 (1 : Fin 2)
  have hv : (psiLinearEquiv 5 2 1 quadratic.h2 quadratic.hk).symm packed = ![0, u] := by
    rw [LinearEquiv.symm_apply_eq]
    decide +kernel
  exact h.trans (congrFun hv (1 : Fin 2))

private def checkRuntime : IO Unit := do
  unless (offCube.observe Y).val == (1 : PrimePowTwoRing 5 2) do
    throw <| IO.userError "the weight of X at (2,3) should be 2 times (1 - 3) modulo five"
  let ext := quadratic.decode fun _ _ ↦ packed
  unless (quadratic.observe packed).val == 2 && (ext.get 1).val == u.val do
    throw <| IO.userError "wrong evaluation or decoded coordinate over the quadratic extension"
  let table := padded.decode msg
  unless (table.get 9).val == (1 : R) && (table.get 13).val == (0 : R) do
    throw <| IO.userError "wrong packed index or nonzero padding"

end ArkLibTest.PackedTrace

/-- Check packing over base and extension scalars and the layout of a padded table. -/
def main : IO Unit := ArkLibTest.PackedTrace.checkRuntime
