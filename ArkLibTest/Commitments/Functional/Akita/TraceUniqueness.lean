/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.Commitments.Functional.Akita.TraceUniqueness

/-!
# Comparing successful backward steps

The slots are response, partial and inner digit, in that order. The first
comparison changes the opening point, D, its image, both challenges, the unit
factor, the alphabet and the size of the table. The two controls use a zero
matrix to separate equality of source blocks from equality of raw digits.
The largest radius tested is 13, below half the field order 37.

Parts of this file were produced with OpenAI Codex.
-/

namespace TraceUniquenessTest

open Akita.TraceFold ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open VanishingCheck.DigitRange VanishingCheck.DigitRange.Fusion

/--
info: 'Akita.TraceFold.WeakOpening.Certified.compare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.WeakOpening.Certified.compare

/--
info: 'Akita.TraceFold.WeakOpening.Certified.source_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.WeakOpening.Certified.source_eq_iff

/--
info: 'Akita.TraceFold.Fork.backward_source_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Fork.backward_source_eq_iff

private instance : Fact (Nat.Prime 37) := ⟨by decide⟩
private abbrev F := ZMod 37
private def digit : Encoding := ⟨4, 1, by decide⟩

private def p : Shape where
  a := 0
  b := 0
  d := 0
  outer_le := by decide
  opening_le := by decide
  blocks := 1
  positions := 1
  sliceBits := 0
  slices_le := by decide
  nA := 1
  nB := 1
  nD := 1
  source := digit
  response := digit
  opening := digit

private def data (a b d point first src : F) : Instance 37 p where
  challenge _ := Rq.constRq _ first
  position _ := Rq.constRq _ point
  A _ _ := Rq.constRq _ a
  B _ _ := Rq.constRq _ b
  D _ _ := Rq.constRq _ d
  outer _ _ := Rq.constRq _ (b * a * src)
  opening _ := Rq.constRq _ (d * point * src)

private def claim (value : F) : Opening 37 p F where
  block _ := 1
  basis _ := 1
  scale := 1
  scale_ne := one_ne_zero
  value := value

private def family (k : ℕ) (a point first last src : F) : Fork 37 p k where
  rest _ _ := Rq.constRq _ last
  table t z :=
    match (finFunctionFinEquiv z).val with
    | 0 => (if t.val = 0 then first else last) * src
    | 1 => point * src
    | 2 => a * src
    | _ => 0
  left _ := 0
  right _ := 1

variable {k : ℕ} {κ : ℕ} {b : Base}

private def accepts (x : Instance 37 p) (o : Opening 37 p F) (f : Fork 37 p k)
    (b : Base) (κ : ℕ) : Bool :=
  decide (∀ i, f.factor x i * Rq.inv _ (f.factor x i) = 1) &&
  decide (∀ i, Rq.l1Norm (powTwoCyclotomic p.a) (f.factor x i) ≤ κ) &&
  (List.finRange (p.blocks.val + 1)).all fun t ↦
    let w := f.table t
    let rows := (f.child x t).equations (k := k)
    (List.finRange p.ringCount).all (fun j ↦
      let r := rows j
      decide (dot r.coeff (r.atTable w).z = r.target)) &&
    (o.scalar (RingHom.id F)).residual w == 0 &&
    (List.finRange (2 ^ k)).all fun i ↦
      VanishingCheck.DigitRange.residual b (w (finFunctionFinEquiv.symm i)) == 0

private theorem checked {x : Instance 37 p} {o : Opening 37 p F} {f : Fork 37 p k}
    (h : accepts x o f b κ = true) :
    f.Siblings x κ ∧ f.Exact x o (RingHom.id F) b := by
  simp only [accepts, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  constructor
  · refine ⟨?_, fun i ↦ IsUnit.of_mul_eq_one _ (h.1.1 i), h.1.2⟩
    intro i j ne
    exact (ne (Subsingleton.elim (α := Fin 1) j i)).elim
  constructor
  · intro t
    exact ((f.child x t).equations_iff (f.table t)).mp (h.2 t).1.1
  · exact fun t ↦ (o.scalar_iff (RingHom.id F) (f.table t)).mp (h.2 t).1.2
  · intro t z
    apply (residual_eq_zero_iff b _).mp
    simpa only [Equiv.symm_apply_apply] using (h.2 t).2 (finFunctionFinEquiv z)

private def x := data 1 1 1 1 0 1
private def y := data 1 1 3 2 1 1
private def f := family 2 1 1 0 1 1
private def g := family 3 1 2 1 3 1

example (hf : accepts x (claim 1) f .b4 1 = true) (hg : accepts y (claim 2) g .b8 2 = true)
    (u : WeakOpening 37 p 2) (v : WeakOpening 37 p 3)
    (hu : f.backward x = .ok u) (hv : g.backward y = .ok v) :
    u.projection = v.projection ↔ ¬ ∃ loc, u.SourceConflict v x.commitment 13 5 loc := by
  obtain ⟨hs, he⟩ := checked hf
  obtain ⟨hs', he'⟩ := checked hg
  exact Fork.backward_source_eq_iff hs he hu hs' he' hv rfl

private instance (u : WeakOpening 37 p 2) (v : WeakOpening 37 p 3)
    (c : SourceCommitment 37 p) (ηA ηB : ℕ) (loc : Fin p.slices ⊕ Fin p.blocks.val) :
    Decidable (u.SourceConflict v c ηA ηB loc) := by
  cases loc <;> simp only [WeakOpening.SourceConflict] <;> infer_instance

/-- Both runs succeed with different factors. Using the smaller alphabet on
the second run instead would reject its response digit 3. -/
private def agreement : Option Bool := do
  let u ← (f.backward x).toOption
  let v ← (g.backward y).toOption
  return decide (u.projection = v.projection ∧ u.factor ≠ v.factor ∧
    u.firstDifference v = none ∧ partialDigits p u.table ≠ partialDigits p v.table)

/-- info: (true, true, false, some true) -/
#guard_msgs (whitespace := lax) in
#eval (accepts x (claim 1) f .b4 1, accepts y (claim 2) g .b8 2,
  accepts y (claim 2) g .b4 2, agreement)

/-- Both controls have the same public payload on the left and right.
With A zero only the blocks differ. With B zero the differing slice takes
priority. The two endpoints -2 and 3 are exactly five apart. -/
private def control (a b : F) : Option (String × Bool × Bool) := do
  let l := data a b 1 1 0 (-2)
  let r := data a b 1 1 0 3
  let left := family 2 a 1 0 1 (-2)
  let right := family 3 a 1 0 1 3
  guard (l.outer = r.outer)
  guard (accepts l (claim (-2)) left .b4 1)
  guard (accepts r (claim 3) right .b8 1)
  let u ← (left.backward l).toOption
  let v ← (right.backward r).toOption
  guard (u.projection ≠ v.projection)
  let loc ← u.firstDifference v
  let label := match loc with
    | .inl _ => "slice"
    | .inr _ => "block"
  guard (u.SourceConflict v l.commitment 10 5 loc)
  return (label, decide (u.SourceConflict v l.commitment 5 5 loc),
    decide (u.SourceConflict v l.commitment 4 4 loc))

/-- info: (some ("block", true, false), some ("slice", true, false),
    false) -/
#guard_msgs (whitespace := lax) in
#eval (control 0 1, control 1 0,
  decide ((data 1 1 1 1 0 (-2)).outer = (data 1 1 1 1 0 3).outer))

end TraceUniquenessTest
