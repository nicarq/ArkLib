/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.Commitments.Functional.Akita.TraceSuccessor

/-!
# Successor consistency under two folding children

Each child has two evaluation points with eight batching leaves apiece.
The last path is indexed by seven. The parent reads its response from slot
zero and the partial from slot one.

Parts of this file were produced with OpenAI Codex.
-/

namespace TraceSuccessorTest

open Akita.TraceFold ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus Rewinding
open CompPoly VanishingCheck.DigitRange VanishingCheck.DigitRange.Fusion RingSwitching.Lift.Batching

/--
info: 'Akita.TraceFold.SuccessorTree.certified' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.SuccessorTree.certified

/--
info: 'Akita.TraceFold.Descendants.backward_binding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Descendants.backward_binding

/-- A successful recursive opening can supply the source certificate at each
leaf. The instances and opening claims may vary across leaves, provided
the commitment and the bounds are fixed. -/
example {q r s κ : ℕ} [Fact (Nat.Prime q)] {parent next : Shape}
    {E L : Type} [Field L] (T : SuccessorTree q parent next E r s)
    (φ : ZMod q →+* L) (b : Base)
    (h : ∀ i path, ∃ (x : Instance q next) (o : Opening q next L),
      x.commitment = T.commitment ∧ (T.leaf i path).Valid x o φ b κ) :
    T.Covered (2 * κ * differenceBound b next.response) (b.size - 1) := by
  have cert (i path) :
      (T.leaf i path).Certified T.commitment b κ (differenceBound b next.response) := by
    obtain ⟨x, o, hx, ho⟩ := h i path
    rw [← hx]
    exact ho.certified
  intro i path
  refine ⟨b, b, κ, κ, _, _, cert 0 0, cert i path, ?_, ?_⟩
  · rw [mul_assoc, two_mul]
  · omega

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

private def plan : Plan 37 p F 3 3 where
  inst := ⟨0, 0, 0, 0, 0, 0, 0⟩
  opening := ⟨0, 0, 1, one_ne_zero, 0⟩
  quotient _ := digit
  space := by decide
  slots := by decide

private def points : Fin 2 ↪ F where
  toFun i := i.val
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

private def treeFor (e : Fin 2 ↪ F) : VecTree (fun _ : Fin 3 ↦ F) (fun _ ↦ 2) where
  leaf path i := e (path i)
  causal path path' i h := by rw [h i le_rfl]

private abbrev binary := treeFor points

private theorem structured (e : Fin 2 ↪ F) :
    (treeFor e).IsStructured (fun _ ch ↦ Function.Injective ch) := by
  intro path i a b h
  apply e.injective
  simpa [VecTree.siblings, treeFor] using h

private def zero : WeakOpening 37 p 2 := ⟨0, fun _ ↦ 1, 0⟩
private def empty : SourceCommitment 37 p := ⟨0, 0, 0⟩

private def family (branch : Fin (p.blocks.val + 1) → SuccessorTree 37 p p F 2 3) :
    Descendants 37 p p F 2 3 where
  rest _ _ := 1
  left _ := 0
  right _ := 1
  branch := branch

private def honest := family fun _ ↦ ⟨empty, points, fun _ ↦ binary, fun _ _ ↦ zero⟩

private theorem read_zero {e : ℕ} (col : Column 37 2 e) : read col 0 = 0 := by
  apply Subtype.ext
  rw [CPolynomial.eq_iff_coeff]
  intro j
  rw [Rq.zero_val, CPolynomial.coeff_zero]
  by_cases hj : j < (powTwoCyclotomic (R := F) e).φ.natDegree
  · exact (coeff_read col 0 ⟨j, hj⟩).trans (zero_dotProduct _)
  · exact Rq.coeff_eq_zero_of_natDegree_le _ _ (le_of_not_gt hj)

private theorem certificate : zero.Certified empty .b4 1 1 := by
  constructor
  · exact fun _ ↦ isUnit_one
  · intro i
    change Rq.l1Norm _ 1 ≤ 1
    rw [Rq.l1Norm_one _ (by rw [powTwoCyclotomic_natDegree]; decide)]
  · intro i
    refine Finset.sup_le fun j _ ↦ Finset.sup_le fun l _ ↦ ?_
    simp only [zero, scalarVecMul_apply, Pi.zero_apply, mul_zero, Rq.zero_val,
      CPolynomial.coeff_zero, ZMod.valMinAbs_zero, Int.natAbs_zero, Nat.zero_le]
  · intro i j
    exact (dot_zero_left _).trans (read_zero _).symm
  · intro s
    funext j
    exact dot_zero_left _
  · intro s
    apply innerDigits_mem
    exact fun _ ↦ ⟨0, by decide, Or.inl Nat.cast_zero.symm⟩

private def atSlot {shape : Shape} (slot : ℕ) : Decoder 37 shape 3 := fun grid z ↦
  if (finFunctionFinEquiv z).val = slot then
    (grid ⟨0, shape.blocks.pos⟩ ⟨0, shape.positions.pos⟩).val.coeff 0
  else 0

private theorem zero_table : zero.tableOf (atSlot 0) = 0 := by
  funext z
  simp only [WeakOpening.tableOf, atSlot, zero, matVecMul_apply, dot_eq_sum,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, Rq.zero_val, CPolynomial.coeff_zero,
    ite_self]

private theorem siblings : (honest.fork (atSlot 0)).Siblings plan.inst 1 := by
  have hf (i) : (honest.fork (atSlot 0)).factor plan.inst i = 1 := by
    change (Fin.cons (α := fun _ ↦ Fin p.blocks.val → Native 37 p.a)
      0 (fun _ _ ↦ 1) (Fin.succ (0 : Fin 1)) i) - (0 : Native 37 p.a) = 1
    rw [Fin.cons_succ, sub_zero]
  constructor
  · intro i j ne
    exact (ne (Subsingleton.elim (α := Fin 1) j i)).elim
  · intro i
    rw [hf]
    exact isUnit_one
  · intro i
    rw [hf, Rq.l1Norm_one _ (by rw [powTwoCyclotomic_natDegree]; decide)]

private theorem target_zero (t : Fin (p.blocks.val + 1)) (a : F) (i : Cube 3) :
    (((honest.fork (atSlot 0)).childPlan plan t).rows (RingHom.id F) a i).target = 0 := by
  have ht : ∀ j,
      (((honest.fork (atSlot 0)).child plan.inst t).equations (k := 3) j).target = 0 := by
    change ∀ j : Fin 4,
      (((honest.fork (atSlot 0)).child plan.inst t).equations (k := 3) j).target = 0
    intro j
    fin_cases j <;> rfl
  unfold Plan.rows
  dsimp only
  split
  · simp only [Fork.childPlan, Equation.evaluated, publicRow, ht, Rq.zero_val,
      CPolynomial.eval₂_horner_eq_eval₂, CPolynomial.eval₂_toPoly, CPolynomial.toPoly_zero,
      Polynomial.eval₂_zero]
  · split <;> rfl

private theorem checks (t : Fin (p.blocks.val + 1)) :
    (honest.branch t).Checks
      ((honest.fork (atSlot 0)).childPlan plan t) (RingHom.id F) .b4 (atSlot 0) := by
  refine ⟨fun _ ↦ structured points, fun i path ↦ ?_⟩
  have hz : ((honest.branch t).leaf i path).tableOf (atSlot 0) = 0 := zero_table
  rw [hz]
  refine ⟨fun _ ↦ ⟨0, by decide, Or.inl Nat.cast_zero.symm⟩, ?_, fun _ h ↦ (by simp at h)⟩
  change row _ (0 : Cube 3 → F) =
    (batch (((honest.fork (atSlot 0)).childPlan plan t).rows (RingHom.id F) _)
      (binary.leaf path)).target
  simp [row, batch, target_zero, RingSwitching.Residue.batchValue]

example : ((honest.fork (atSlot 0)).extract plan.inst).Valid plan.inst plan.opening
    (RingHom.id F) .b4 1 := by
  have hc (t) : (honest.branch t).Covered 2 3 :=
    fun _ _ ↦ ⟨.b4, .b4, 1, 1, 1, 1, certificate, certificate, by decide, by decide⟩
  have h := honest.backward_binding plan (atSlot 0) siblings hc checks
  have hm : honest.mismatch = none :=
    honest.mismatch_eq_none.mpr fun t ↦
      (honest.branch t).mismatch_eq_none.mpr fun _ _ ↦ rfl
  have ha : (honest.fork (atSlot 0)).Agree := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Descendants.backward, hm, Fork.backward,
    (honest.fork (atSlot 0)).mismatch_eq_none.mpr ha] at h
  exact h

/-- Two radix-four inner digits in slots 4 and 5. In the base-eight
alphabet both (0, 0) and (-4, 1) represent zero. -/
private def n : Shape :=
  { p with source := ⟨4, 2, by decide⟩, opening := ⟨4, 2, by decide⟩ }
private abbrev Leaf := WeakOpening 37 n 3

private def alternate (u : Leaf) : Leaf :=
  { u with table := fun z ↦
      match (finFunctionFinEquiv z).val with
      | 4 => -4
      | 5 => 1
      | _ => 0 }

private def otherBlock (u : Leaf) : Leaf :=
  { u with source := fun _ j ↦ if j.val = 0 then 1 else 0 }

private def reversed : Fin 2 ↪ F := (Equiv.swap 0 1).toEmbedding.trans points

private def trial (edit : Leaf → Leaf) : Descendants 37 p n F 3 3 where
  rest _ _ := 1
  left _ := 0
  right _ := 1
  branch t := {
    commitment := ⟨(fun _ j ↦ if j.val = 0 then 0 else 1),
      (fun _ j ↦ if j.val = 0 ∨ t.val = 0 then 1 else 4), 0⟩
    point := if t.val = 0 then points else reversed
    tree _ := treeFor (if t.val = 0 then reversed else points)
    leaf i path :=
      let blank : Leaf := ⟨0, fun _ ↦ 1, 0⟩
      let u := if t.val = 0 then otherBlock blank else blank
      if t.val = 1 ∧ i.val = 1 ∧ (finFunctionFinEquiv path).val = 7 then edit u else u }

private def observe (D : Descendants 37 p n F 3 3) (slot : ℕ) : String :=
  match D.backward (atSlot slot) plan.inst with
  | .ok u => s!"source {(u.source ⟨0, by decide⟩ ⟨0, by decide⟩).val.coeff 0 |>.valMinAbs}"
  | .error (.inl (t, i, j, loc)) =>
    let kind := match loc with
      | .inl _ => "slice"
      | .inr _ => "block"
    s!"{kind} at {t.val}/{i.val}/{j.val}"
  | .error (.inr (.opening t)) => s!"opening at {t.val}"
  | .error (.inr (.outer t _)) => s!"outer at {t.val}"

/-- info: ("source -1", "source -1", "source -1") -/
#guard_msgs (whitespace := lax) in
#eval (observe (trial id) 0, observe (trial fun u ↦ { u with factor := fun _ ↦ -1 }) 0,
  observe (trial fun u ↦ { u with table := cell 37 3 2 }) 0)

/-- info: ("opening at 1", "block at 1/1/7", "slice at 1/1/7") -/
#guard_msgs (whitespace := lax) in
#eval (observe (trial id) 1, observe (trial otherBlock) 1, observe (trial alternate) 1)

/-- Both source components differ at paths 5 and 7. The scan reports
the earlier path and checks the slice before the block. -/
private def several : Descendants 37 p n F 3 3 :=
  let D := trial otherBlock
  { D with branch := fun t ↦
      { D.branch t with leaf := fun i path ↦
          let u := (D.branch t).leaf i path
          if t.val = 1 ∧ i.val = 1 ∧ (finFunctionFinEquiv path).val ∈ [5, 7] then
            (alternate (otherBlock u))
          else u } }

/-- info: "slice at 1/1/5" -/
#guard_msgs in
#eval observe several 0

/-- At each successor leaf, check the actual scale, bounds, matrix
equations and the alphabet of the entire table. -/
private def checkLeaf (c : SourceCommitment 37 n) (u : Leaf) : Bool :=
  decide (∀ i, u.factor i * Rq.inv _ (u.factor i) = 1) &&
  decide (∀ i, Rq.l1Norm _ (u.factor i) ≤ 1) &&
  decide (∀ i, vecLInftyNorm _ (scalarVecMul (u.factor i) (u.source i)) ≤ 1) &&
  decide (∀ i r, matVecMul c.A (u.source i) r = read (innerRead n r i) u.table) &&
  decide (∀ j, matVecMul c.B (innerDigits n u.table j) = c.outer j) &&
  (List.finRange 8).all fun i ↦
    VanishingCheck.DigitRange.residual .b8 (u.table (finFunctionFinEquiv.symm i)) == 0

private abbrev Family := Descendants 37 p n F 3 3

private def localChecks (D : Family) (slot : ℕ) (t : Fin (p.blocks.val + 1))
    (i : Fin (2 * 2 ^ p.a)) (path : Cube 3) :=
  let T := D.branch t
  let P := (D.fork (atSlot slot)).childPlan plan t
  let leaf := T.leaf i path
  let w := leaf.tableOf (atSlot slot)
  let z := batch (P.rows (RingHom.id F) (T.point i)) ((T.tree i).leaf path)
  (checkLeaf T.commitment leaf,
    ((List.finRange 8).all fun v ↦
      VanishingCheck.DigitRange.residual .b4 (w (finFunctionFinEquiv.symm v)) == 0) &&
      decide (row z.weight w = z.target))

open PathMatrix

private instance (T : SuccessorTree 37 p n F 3 3) (m : SuccessorTree.Mismatch p n 3) :
    Decidable (T.Conflict 2 7 m) := by
  rcases m with ⟨i, j, loc⟩
  cases loc <;> simp only [SuccessorTree.Conflict, WeakOpening.SourceConflict] <;> infer_instance

/-- Recheck both kinds of reported location against their respective matrices. -/
private def reported (D : Family) (slot : ℕ) : Option Bool :=
  match D.backward (atSlot slot) plan.inst with
  | .ok _ => none
  | .error (.inl (t, m)) => some (decide ((D.branch t).Conflict 2 7 m))
  | .error (.inr loc) =>
    some (ModuleSIS.relation _ (short p (fun _ ↦ 3) loc.tag)
      (matrix plan.inst loc.tag) ((D.fork (atSlot slot)).difference loc))

private theorem checkLeaf_sound {c : SourceCommitment 37 n} {u : Leaf}
    (h : checkLeaf c u = true) : u.Certified c .b8 1 1 := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hu, hs⟩, hb⟩, hi⟩, ho⟩, hd⟩ := h
  refine ⟨fun i ↦ IsUnit.of_mul_eq_one _ (hu i), hs, hb, hi, ho, innerDigits_mem n ?_⟩
  intro x
  apply (VanishingCheck.DigitRange.residual_eq_zero_iff .b8 _).mp
  simpa only [Equiv.symm_apply_apply] using hd (finFunctionFinEquiv x)

/-- Given admissible siblings and structured trees, passing both local
checks at every leaf ensures that either error passes its matrix check. -/
example (D : Family) (slot : ℕ)
    (hs : (D.fork (atSlot slot)).Siblings plan.inst 1)
    (hd : ∀ t i, ((D.branch t).tree i).IsStructured (fun _ ch ↦ Function.Injective ch))
    (h : ∀ t i path, localChecks D slot t i path = (true, true)) :
    reported D slot ≠ some false := by
  have hc (t) : (D.branch t).Covered 2 7 := by
    intro i path
    refine ⟨.b8, .b8, 1, 1, 1, 1, checkLeaf_sound ?_, checkLeaf_sound ?_, by decide, by decide⟩
    · exact congrArg Prod.fst (h t 0 0)
    · exact congrArg Prod.fst (h t i path)
  have hv (t) : (D.branch t).Checks ((D.fork (atSlot slot)).childPlan plan t)
      (RingHom.id F) .b4 (atSlot slot) := by
    refine ⟨hd t, fun i path ↦ ?_⟩
    have hz := congrArg Prod.snd (h t i path)
    simp only [localChecks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, forall_const, beq_iff_eq] at hz
    refine ⟨fun x ↦ ?_, hz.2, fun _ he ↦ (by simp at he)⟩
    apply (VanishingCheck.DigitRange.residual_eq_zero_iff .b4 _).mp
    have hx := hz.1 (finFunctionFinEquiv x)
    rw [Equiv.symm_apply_apply] at hx
    exact hx
  have spec := D.backward_binding plan (atSlot slot) hs hc hv
  unfold reported
  cases he : D.backward (atSlot slot) plan.inst with
  | ok u => simp
  | error loc =>
    rw [he] at spec
    rcases loc with ⟨t, m⟩ | loc
    · change some (decide ((D.branch t).Conflict 2 7 m)) ≠ some false
      exact fun heq ↦ of_decide_eq_false (Option.some.inj heq) spec
    · change ModuleSIS.relation _ (short p (fun _ ↦ 3) loc.tag)
        (matrix plan.inst loc.tag) ((D.fork (atSlot slot)).difference loc) = true at spec
      exact fun heq ↦ Bool.noConfusion (spec.symm.trans (Option.some.inj heq))

/-- info: (none, some true, some true, some true) -/
#guard_msgs (whitespace := lax) in
#eval (reported (trial id) 0, reported (trial id) 1,
  reported (trial otherBlock) 1, reported (trial alternate) 1)

private def runChecks (edit : Leaf → Leaf) (slot : ℕ) :=
  let checks := (List.finRange (p.blocks.val + 1)).flatMap fun t ↦
    (List.finRange (2 * 2 ^ p.a)).flatMap fun i ↦
      (List.finRange 8).map fun j ↦
        localChecks (trial edit) slot t i (finFunctionFinEquiv.symm j)
  (checks.countP Prod.fst, checks.countP Prod.snd)

/-- The last leaf exceeds both the source bound of 1 and the base-four
alphabet, whose upper endpoint is 1. -/
private def tooLarge (u : Leaf) : Leaf :=
  { u with source := fun _ j ↦ if j.val = 0 then 2 else 0 }

/-- info: [(32, 32), (32, 32), (32, 32), (32, 32), (31, 31)] -/
#guard_msgs (whitespace := lax) in
#eval [runChecks id 0, runChecks id 1, runChecks otherBlock 1, runChecks alternate 1,
  runChecks tooLarge 0]

/-- info: ("outer at 1", some true, 32, 32) -/
#guard_msgs (whitespace := lax) in
#eval (observe (trial id) 2, reported (trial id) 2, runChecks id 2)

/-- The second source coordinate changes the inner image. Its difference
is short, but the certificate and the reported matrix check both fail.
Slot 8 is outside the cube, so every decoded table is zero. -/
private def wrongImage (u : Leaf) : Leaf :=
  { u with source := fun _ j ↦ if j.val = 1 then 1 else 0 }

/-- info: (some false, 31, 32) -/
#guard_msgs (whitespace := lax) in
#eval (reported (trial wrongImage) 8, runChecks wrongImage 8)

/-- A unit quotient for the zero fold equation contributes a multiple
of X + 1. At the root every path passes. Away from it exactly the path
selecting the fold row fails, even though every digit is in range. -/
private def rowFails (e : Fin 2 ↪ F) (flip : Bool) :=
  let D := trial id
  let T : SuccessorTree 37 p n F 3 3 := { D.branch 0 with
    point := e
    tree := fun i ↦ treeFor (if (i.val == 0) == flip then reversed else points) }
  let changed := { D with branch := fun _ ↦ T }
  (List.finRange 2).flatMap fun i ↦
    (List.finRange 8).filterMap fun j ↦
      let path : Cube 3 := finFunctionFinEquiv.symm j
      if (localChecks changed 3 0 i path).2 then none else some (i.val, j.val)

private def roots : Fin 2 ↪ F where
  toFun i := if i.val = 0 then -1 else 0
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- info: ([(1, 7)], [(1, 0)], [(0, 0)]) -/
#guard_msgs (whitespace := lax) in
#eval (rowFails roots false, rowFails roots true,
  rowFails ((Equiv.swap 0 1).toEmbedding.trans roots) false)

end TraceSuccessorTest
