/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.Commitments.Functional.Akita.TraceTrees

/-!
# A chain of siblings with no common center

Each edge changes one challenge, by `2`, `3` and `X` in order. The response moves
from zero to `2`, `2 + 3X` and `2 + 5X`. It uses two radix-four digits over the
common eight-element alphabet. The last difference requires inversion of `X`.
`checked` connects both executable checks to the hypotheses of `backward_spec`.
The final example supplies a full family of batching trees for a zero table.

Parts of this file were produced with OpenAI Codex.
-/

namespace TraceBackwardTest

open Akita.TraceFold ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open CompPoly VanishingCheck.DigitRange VanishingCheck.DigitRange.Fusion
open Rewinding RingSwitching.Lift.Batching

/--
info: 'Akita.TraceFold.response_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.response_sub_le

/--
info: 'Akita.TraceFold.PathConflict.distance_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.PathConflict.distance_le

/--
info: 'Akita.TraceFold.Fork.backward_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Fork.backward_spec

/--
info: 'Akita.TraceFold.Fork.backward_of_trees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Fork.backward_of_trees

private instance : Fact (Nat.Prime 97) := ⟨by decide⟩
private abbrev F := ZMod 97

private def digit : Encoding := ⟨8, 1, by decide⟩

private def shape : Shape where
  a := 1
  b := 0
  d := 0
  outer_le := by decide
  opening_le := by decide
  blocks := 3
  positions := 1
  sliceBits := 1
  slices_le := by decide
  nA := 1
  nB := 1
  nD := 1
  source := digit
  response := ⟨4, 2, by decide⟩
  opening := digit

private def data : Instance 97 shape where
  challenge := 0
  position _ := 1
  A _ _ := 1
  B _ _ := 1
  D _ _ := 1
  outer s _ := Rq.constRq _ (if s.val = 0 then 1 else 3)
  opening _ := Rq.constRq _ 4

private def opening : Opening 97 shape F where
  block _ := 1
  basis _ := 1
  scale := 1
  scale_ne := one_ne_zero
  value := 4

private def table (t : Fin (shape.blocks.val + 1)) (x : Cube 5) : F :=
  match (finFunctionFinEquiv x).val with
  | 0 => if t.val > 0 then 2 else 0
  | 1 => if t.val = 2 then 3 else if t.val = 3 then 1 else 0
  | 3 => if t.val = 3 then 1 else 0
  | 4 | 7 | 10 | 13 => 1
  | 8 | 14 => 2
  | _ => 0

private def chain (edit : Cube 5 → F) : Fork 97 shape 5 where
  rest j i :=
    if j.val < i.val then 0
    else if i.val = 2 then Rq.mk _ CPolynomial.X
    else Rq.constRq _ (i.val + 2 : ℕ)
  table t := if t.val = 0 then table t + edit else table t
  left i := i.castSucc
  right i := i.succ

private def passes (f : Fork 97 shape 5) : Bool :=
  (List.finRange (shape.blocks.val + 1)).all fun t ↦
    let w := f.table t
    let rows := (f.child data t).equations (k := 5)
    (List.finRange shape.ringCount).all (fun j ↦
      let r := rows j
      decide (dot r.coeff (r.atTable w).z = r.target)) &&
    (opening.scalar (RingHom.id F)).residual w == 0 &&
    (List.finRange 32).all fun i ↦
      VanishingCheck.DigitRange.residual .b8 (w (finFunctionFinEquiv.symm i)) == 0

private def siblings (f : Fork 97 shape 5) : Bool :=
  decide (∀ i j, j ≠ i →
    (f.child data (f.right i)).challenge j = (f.child data (f.left i)).challenge j) &&
  decide (∀ i, f.factor data i * Rq.inv _ (f.factor data i) = 1) &&
  decide (∀ i, Rq.l1Norm (powTwoCyclotomic shape.a) (f.factor data i) ≤ 3)

private theorem checked (f : Fork 97 shape 5) (hs : siblings f = true) (hp : passes f = true) :
    f.Siblings data 3 ∧ f.Exact data opening (RingHom.id F) .b8 := by
  simp only [siblings, Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [passes, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hp
  constructor
  · exact ⟨hs.1.1, fun i ↦ IsUnit.of_mul_eq_one _ (hs.1.2 i), hs.2⟩
  constructor
  · intro t
    apply ((f.child data t).equations_iff (f.table t)).mp
    exact (hp t).1.1
  · exact fun t ↦ (opening.scalar_iff (RingHom.id F) (f.table t)).mp (hp t).1.2
  · intro t x
    apply (residual_eq_zero_iff .b8 _).mp
    simpa only [Equiv.symm_apply_apply] using (hp t).2 (finFunctionFinEquiv x)

example (f : Fork 97 shape 5) (hs : siblings f = true) (hp : passes f = true)
    (loc : Fork.Path shape) (h : f.backward data = .error loc) : f.Conflict data .b8 loc := by
  obtain ⟨ha, he⟩ := checked f hs hp
  have spec := Fork.backward_spec ha he
  rw [h] at spec
  exact spec

example (f : Fork 97 shape 5) (hs : siblings f = true) (hp : passes f = true)
    (u : WeakOpening 97 shape 5) (h : f.backward data = .ok u) :
    u.Valid data opening (RingHom.id F) .b8 3 := by
  obtain ⟨ha, he⟩ := checked f hs hp
  have spec := Fork.backward_spec ha he
  rw [h] at spec
  exact spec

private def recovered (f : Fork 97 shape 5) : Option (List (ℕ × ℕ)) := do
  let u ← (f.backward data).toOption
  return (List.finRange shape.blocks.val).map fun i ↦
    let a := (u.source i ⟨0, by decide⟩).val
    ((a.coeff 0).val, (a.coeff 1).val)

private def swap (i : ℕ) : Cube 5 → F := cell 97 5 (i+1) - cell 97 5 i

/-- info:
[(true, true, some [(1, 0), (0, 1), (2, 0)]),
 (true, true, none), (true, true, none), (true, false, none)]
-/
#guard_msgs (whitespace := lax) in
#eval [0, swap 4, swap 10, cell 97 5 4].map fun edit ↦
  (siblings (chain edit), passes (chain edit), recovered (chain edit))

/-- info: [(2, 2), (3, 3), (1, 2)] -/
#guard_msgs (whitespace := lax) in
#eval (List.finRange shape.blocks.val).map fun i ↦
  let c := (chain 0).factor data i
  (Rq.l1Norm (powTwoCyclotomic 1) c, vecLInftyNorm (powTwoCyclotomic 1) ((chain 0).delta i))

/-- info: (35, 35) -/
#guard_msgs (whitespace := lax) in
#eval (differenceBound .b8 shape.response,
  vecLInftyNorm (powTwoCyclotomic 1)
    (response shape (fun _ : Cube 5 ↦ (3 : F)) - response shape (fun _ : Cube 5 ↦ -4)))

/-- info: [(false, true), (true, false)] -/
#guard_msgs (whitespace := lax) in
#eval [swap 4, swap 10].map fun edit ↦
  let f := chain edit
  (decide (partialDigits shape (f.table 0) = partialDigits shape (f.table 1)),
   decide (innerDigits shape (f.table 0) = innerDigits shape (f.table 1)))

/-- Over this field, `22² = -1`. The nonzero difference `X + 22` fails the
inverse identity. The path comparison alone cannot certify the sibling condition. -/
private def badPair : Fork 97 shape 5 :=
  { chain 0 with
    rest j i := if i.val = 2 ∧ j.val = 2 then Rq.mk _ CPolynomial.X + Rq.constRq _ 22
      else (chain 0).rest j i }

/-- info: (true, false, true, false) -/
#guard_msgs (whitespace := lax) in
#eval
  let c := badPair.factor data 2
  (decide (c ≠ 0), decide (c * Rq.inv _ c = 1), badPair.mismatch.isNone, siblings badPair)

/-- info:
[none, some (Akita.TraceFold.Fork.Path.opening 1), some (Akita.TraceFold.Fork.Path.outer 1 0)]
-/
#guard_msgs (whitespace := lax) in
#eval [0, swap 4, swap 10].map fun edit ↦
  match (chain edit).backward data with
  | .ok _ => none
  | .error loc => some loc

private def emptyPlan : Plan 97 shape F 5 3 where
  inst := { data with outer := 0, opening := 0 }
  opening := { opening with value := 0 }
  quotient _ := digit
  space := by decide
  slots := by decide

private def star : Fork 97 shape 5 where
  rest i j := if i = j then 1 else 0
  table _ := 0
  left _ := 0
  right i := i.succ

private theorem admissible : star.Siblings emptyPlan.inst 1 := by
  have hf (i) : star.factor emptyPlan.inst i = 1 := by
    simp [Fork.factor, Fork.child, star, emptyPlan, data]
  constructor
  · intro i j hij
    simp [Fork.child, star, emptyPlan, data, Ne.symm hij]
  · intro i
    rw [hf]
    exact isUnit_one
  · intro i
    rw [hf, Rq.l1Norm_one _ (by rw [powTwoCyclotomic_natDegree]; decide)]

private def binary : VecTree (fun _ : Fin 3 ↦ F) (fun _ ↦ 2) where
  leaf p r := ((p r).val : F)
  causal p p' r h := by rw [h r le_rfl]

private theorem structured :
    binary.IsStructured (fun _ ch ↦ Function.Injective ch) := by
  intro p r a b h
  have hinj : Function.Injective (fun i : Fin 2 ↦ (i.val : F)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  apply hinj
  simpa [VecTree.siblings, binary] using h

private theorem target_zero (t : Fin (shape.blocks.val + 1)) (a : F) (i : Cube 3) :
    ((star.childPlan emptyPlan t).rows (RingHom.id F) a i).target = 0 := by
  have ht : ∀ j, ((star.child emptyPlan.inst t).equations (k := 5) j).target = 0 := by
    change ∀ j : Fin 5, ((star.child emptyPlan.inst t).equations (k := 5) j).target = 0
    intro j
    fin_cases j <;> rfl
  unfold Plan.rows
  dsimp only
  split
  · simp only [Fork.childPlan, Equation.evaluated, publicRow, ht, Rq.zero_val,
      CPolynomial.eval₂_horner_eq_eval₂, CPolynomial.eval₂_toPoly, CPolynomial.toPoly_zero,
      Polynomial.eval₂_zero]
  · split <;> rfl

private theorem certified (t : Fin (shape.blocks.val + 1)) :
    (star.childPlan emptyPlan t).Certified (RingHom.id F) .b8 (star.table t) := by
  refine ⟨Finset.univ, ?_, fun a _ ↦ ⟨binary, structured, ?_⟩⟩
  · rw [Finset.card_univ, ZMod.card]
    decide
  intro path
  refine ⟨fun _ ↦ ⟨0, by decide, Or.inl Nat.cast_zero.symm⟩, ?_, fun _ h ↦ (by simp at h)⟩
  change row _ (0 : Cube 5 → F) =
    (batch ((star.childPlan emptyPlan t).rows (RingHom.id F) a) (binary.leaf path)).target
  simp [row, batch, target_zero, RingSwitching.Residue.batchValue]

example : (star.extract emptyPlan.inst).Valid emptyPlan.inst emptyPlan.opening
    (RingHom.id F) .b8 1 := by
  have h := star.backward_of_trees emptyPlan (RingHom.id F) admissible certified
  have ha : star.Agree := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fork.backward, star.mismatch_eq_none.mpr ha] at h
  exact h

end TraceBackwardTest
