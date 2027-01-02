/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.Commitments.Functional.Akita.TraceBinding

/-!
# Two matrix roles sharing a six-coefficient setup

The outer matrix reads four degree-one entries. The opening matrix reads three
degree-two entries. The first two coefficients hold the response. The partials
occupy slots 2–7 and the two outer slices occupy slots 8–9 and 10–13.

The first two edits hit different slices of B. The third hits D. Slot 15 is
outside the carried digits. The last two columns use radii 3 and 2. The second
test changes the setup while keeping the same tables.

Parts of this file were produced with OpenAI Codex.
-/

namespace TraceBindingTest

open Akita.TraceFold Akita.TraceFold.PathMatrix ArkLib.Lattices
open ArkLib.Lattices.CyclotomicModulus ArkLib.Lattices.SharedSetup
open VanishingCheck.DigitRange VanishingCheck.DigitRange.Fusion
open scoped ENNReal Rq

/--
info: 'Akita.TraceFold.Fork.backward_binding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Fork.backward_binding

/--
info: 'Akita.TraceFold.Fork.successTag_report' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Fork.successTag_report

/--
info: 'Akita.TraceFold.Fork.pr_disagreement_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Fork.pr_disagreement_le

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private abbrev Setup := Fin 6 → F

private def digit : Encoding := ⟨4, 1, by decide⟩

private def p : Shape where
  a := 1
  b := 0
  d := 1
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
  response := digit
  opening := digit

private theorem fit (i : PathMatrix) : rows p i * cols p i * 2 ^ exponent p i ≤ 6 := by
  cases i <;> decide

private abbrev view := Prefix.view (R := F) (exponent p) (rows p) (cols p) fit

private def data (s : Setup) : Instance 7 p where
  challenge := 0
  position _ := 1
  A _ _ := 1
  B := (view .outer s).1
  D := (view .opening s).1
  outer := 0
  opening := 0

private def opening : Opening 7 p F where
  block := 0
  basis _ := 1
  scale := 1
  scale_ne := one_ne_zero
  value := 0

private def family (slot : ℕ) : Fork 7 p 4 where
  rest i j := if i = j then 1 else 0
  table t a :=
    if (finFunctionFinEquiv a).val ≠ slot then 0
    else if t.val = 0 then -2 else if t.val = 1 ∧ slot ≠ 8 then 1 else 0
  left _ := 0
  right i := i.succ

private def setup : Setup := ![0, 1, 0, 0, 0, 0]

private def accepted (s : Setup) (f : Fork 7 p 4) : Bool :=
  (List.finRange (p.blocks.val + 1)).all fun t ↦
    let w := f.table t
    let eqs := (f.child (data s) t).equations (k := 4)
    (List.finRange p.ringCount).all (fun j ↦
      let r := eqs j
      decide (dot r.coeff (r.atTable w).z = r.target)) &&
    (opening.scalar (RingHom.id F)).residual w == 0 &&
    (List.finRange 16).all fun i ↦ residual .b4 (w (finFunctionFinEquiv.symm i)) == 0

private theorem exact_of_accepted {s : Setup} {f : Fork 7 p 4} (h : accepted s f = true) :
    f.Exact (data s) opening (RingHom.id F) .b4 := by
  simp only [accepted, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  constructor
  · intro t
    apply ((f.child (data s) t).equations_iff (f.table t)).mp
    exact (h t).1.1
  · exact fun t ↦ (opening.scalar_iff (RingHom.id F) (f.table t)).mp (h t).1.2
  · intro t a
    apply (residual_eq_zero_iff .b4 _).mp
    simpa only [Equiv.symm_apply_apply] using (h t).2 (finFunctionFinEquiv a)

private def checked (s : Setup) (η : ℕ) (f : Fork 7 p 4) :=
  successTag (α := exponent p) view (short p (fun _ ↦ η)) s f.report

/--
info:
[(true,
  some (Akita.TraceFold.Fork.Path.outer 1 0),
  some (Akita.TraceFold.PathMatrix.outer),
  some (Akita.TraceFold.PathMatrix.outer)),
 (true, some (Akita.TraceFold.Fork.Path.outer 1 1), some (Akita.TraceFold.PathMatrix.outer), none),
 (true, some (Akita.TraceFold.Fork.Path.opening 1),
  some (Akita.TraceFold.PathMatrix.opening), none),
 (true, none, none, none)]
-/
#guard_msgs (whitespace := lax) in
#eval [8, 13, 7, 15].map fun j ↦
  let f := family j
  (accepted setup f, f.mismatch, checked setup 3 f, checked setup 2 f)

/-- info: [(false, none), (false, none), (false, none)] -/
#guard_msgs (whitespace := lax) in
#eval [8, 13, 7].map fun j ↦
  let s := fun _ : Fin 6 ↦ (1 : F)
  (accepted s (family j), checked s 3 (family j))

private theorem siblings (s : Setup) (slot : ℕ) : (family slot).Siblings (data s) 1 := by
  have hf (i) : (family slot).factor (data s) i = 1 := by
    simp [Fork.factor, Fork.child, family, data]
  constructor
  · intro i j hij
    simp [Fork.child, family, data, Ne.symm hij]
  · intro i
    rw [hf]
    exact isUnit_one
  · intro i
    rw [hf, Rq.l1Norm_one _ (by rw [powTwoCyclotomic_natDegree]; decide)]

example {s : Setup} {slot : ℕ} (h : accepted s (family slot) = true) {loc : Fork.Path p}
    (herr : (family slot).backward (data s) = .error loc) :
    ModuleSIS.relation _ (short p (fun _ ↦ 3) loc.tag) (matrix (data s) loc.tag)
      ((family slot).difference loc) = true := by
  have hb := Fork.backward_binding (siblings s slot) (exact_of_accepted h)
  rw [herr] at hb
  exact hb

private theorem uses (s : Setup) (i : PathMatrix) : (data s).UsesPrefix fit s i := by
  cases i <;> rfl

example {s : Setup} {f : Fork 7 p 4} (h : accepted s f = true) {loc : Fork.Path p}
    (hm : f.mismatch = some loc) : checked s 3 f = some loc.tag :=
  Fork.successTag_report fit (fun _ ↦ 3) (uses s loc.tag) (exact_of_accepted h) hm (by decide)

private def quiet : Fork 7 p 4 := { family 15 with table _ := 0 }

private def mixed (_ : Setup) : ProbComp (Fork 7 p 4) := do
  let flag ← $ᵗ Bool
  return if flag then family 13 else quiet

example :
    Pr{let z ← Fork.sample mixed}[¬z.2.Agree ∧ ∃ x o b, z.2.Exact x o (RingHom.id F) b ∧
      (∀ i, x.UsesPrefix fit z.1 i) ∧ (∀ _ : PathMatrix, b.size - 1 ≤ 3)] ≤ 1 / 2 := by
  refine (Fork.pr_disagreement_le fit (fun _ ↦ 3) mixed (RingHom.id F)).trans ?_
  rw [← SharedSetup.advantage_eq_sum]
  have ha : quiet.Agree := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  unfold advantage experiment
  apply prEvent_bind_le_of_forall_le
  intro s
  simp only [mixed, bind_map_left, prEvent_norm]
  refine (prEvent_mono _ _ (fun flag ↦ flag = true) ?_).trans ?_
  · rintro (_ | _) h
    · simp [Fork.report, quiet.mismatch_eq_none.mpr ha, successTag] at h
    · rfl
  · rw [SampleableType.prEvent_uniformSample]
    simp only [Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton,
      Nat.cast_one, Fintype.card_bool, Nat.cast_ofNat, le_refl]

end TraceBindingTest
