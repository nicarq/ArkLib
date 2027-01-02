/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Akita.TraceBackward
public import ArkLib.Commitments.Functional.Akita.TraceLift
public import ArkLib.Data.MvPolynomial.VecTreeInterpolation

/-!
# Backward extraction from certified batching trees

Each leaf supplies the input relation of the combined range and row check in
Figure 6. `Plan.Certified.exact_branch` recovers the balanced digits from one leaf
and the exact equations by interpolation on VCVio trees. `Fork.backward_of_trees`
then applies the exact-branch theorem. Authentication of the tables, and obtaining
true inputs from accepting protocol subtrees, are separate obligations.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], Figure 6 and Theorem 10.31.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open Rewinding RingSwitching.Lift.Batching VanishingCheck.DigitRange
open VanishingCheck.DigitRange.Fusion

variable {q : ℕ} [Fact (Nat.Prime q)] {k s : ℕ} {p : Shape}
variable {E : Type} [Field E] {b : Base} {κ : ℕ}
variable (P : Plan q p E k s) (φ : ZMod q →+* E)

/-- A fixed table satisfies the input relation of the combined range and row check
at every leaf. The uncompressed path has empty binary support. Each evaluation
point may have a different tree of batching coordinates. -/
def Plan.Certified (b : Base) (w : Cube k → ZMod q) : Prop :=
  ∃ S : Finset E, 2 * 2 ^ p.a ≤ S.card ∧ ∀ a ∈ S,
    ∃ tree : VecTree (fun _ : Fin s ↦ E) (fun _ ↦ 2),
      tree.IsStructured (fun _ ch ↦ Function.Injective ch) ∧ ∀ path,
        let z := batch (P.rows φ a) (tree.leaf path)
        ((), φ ∘ w) ∈ combinedInput z.weight ∅ z.target b

/-- Interpolate the four ring families and scalar row. A single leaf also gives
the common alphabet on the same table, reflected along the field embedding. -/
theorem Plan.Certified.exact_branch {P : Plan q p E k s} {φ : ZMod q →+* E}
    {w : Cube k → ZMod q} (h : P.Certified φ b w) :
    P.Holds φ w ∧ ∀ t, Balanced b (w t) := by
  obtain ⟨S, hS, ht⟩ := h
  constructor
  · apply P.holds_of_trees φ hS
    intro a ha
    obtain ⟨tree, hd, hv⟩ := ht a ha
    have hk : ∀ _ : Fin s, 0 < 2 := fun _ ↦ by decide
    refine ⟨tree.toNested hk, tree.isDistinct_toNested hk hd,
      (tree.vanishes_toNested hk _).mpr ?_⟩
    exact fun path ↦ sub_eq_zero.mpr (hv path).2.1
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hS)
    obtain ⟨tree, _, hv⟩ := ht a ha
    exact fun t ↦ (Balanced.map_iff b φ φ.injective _).mp ((hv (fun _ ↦ 0)).1 t)

namespace Fork

variable (f : Fork q p k)

/-- All children share the schedule and public opening. Only the challenge
vector changes. -/
def childPlan (t : Fin (p.blocks.val + 1)) : Plan q p E k s :=
  { P with inst := f.child P.inst t }

/-- Each child may use different evaluation points and later challenges. All leaves
within one child refer to the same successor table. -/
theorem exact_of_trees (h : ∀ t, (f.childPlan P t).Certified φ b (f.table t)) :
    f.Exact P.inst P.opening φ b where
  rows t := (h t).exact_branch.1.1
  scalar t := (h t).exact_branch.1.2
  digits t := (h t).exact_branch.2

/-- The backward step after the combined inputs have been certified. This
implication does not construct the trees or authenticate the outgoing claims. -/
theorem backward_of_trees (hs : f.Siblings P.inst κ)
    (h : ∀ t, (f.childPlan P t).Certified φ b (f.table t)) :
    match f.backward P.inst with
    | .ok u => u.Valid P.inst P.opening φ b κ
    | .error loc => f.Conflict P.inst b loc :=
  backward_spec hs (f.exact_of_trees P φ h)

end Fork

end Akita.TraceFold
