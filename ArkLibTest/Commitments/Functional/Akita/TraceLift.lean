/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.Commitments.Functional.Akita.TraceWitness

/-!
# Three blocks, two slices and five quotient segments

The three partials and inner images are `X³`, `2`, `3X`. Each challenge is `X`.
The fold and inner equations reduce `X⁴ + 2X + 3X²` to `-1 + 2X + 3X²`.
The fold quotient in (115) is 1. The inner row in (114) subtracts the challenge
sum from A·z, so its quotient is −1. The first outer slice reads a zero after block zero.
The second slice reads both remaining blocks. The opening matrix sees all three.

The mixed-radix example uses two base-16 digits per degree-four coefficient
and three base-eight digits per degree-two coefficient. The main prefix
ends at offset 28. Quotients end at offset 62, leaving two padding cells.

A second example works modulo five. Its partial is −X and its opening
matrix is −2X. Their product has quotient 2 modulo X² + 1. A single digit
2 is outside the base-four range, but −2 + 4 · 1 represents it. The selected
binary digit is −1 in the main prefix.

Parts of this file were produced with OpenAI Codex.
-/

namespace TraceFoldTest

open Akita.TraceFold ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open RingSwitching.Lift.Batching CompPoly VanishingCheck.DigitRange.Fusion
open scoped ENNReal ProbabilityTheory

/--
info: 'Akita.TraceFold.Instance.equations_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Instance.equations_iff

/--
info: 'Akita.TraceFold.Opening.scalar_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Opening.scalar_iff

/--
info: 'Akita.TraceFold.Plan.holds_of_trees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Plan.holds_of_trees

/--
info: 'Akita.TraceFold.Plan.nonAdaptiveSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Plan.nonAdaptiveSoundness

/--
info: 'Akita.TraceFold.Plan.exists_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Plan.exists_complete

/--
info: 'Akita.TraceFold.Plan.exists_balanced_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Plan.exists_balanced_complete

/--
info: 'Akita.TraceFold.Encoding.digit_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Encoding.digit_balanced

/--
info: 'Akita.TraceFold.Plan.exists_mem_combinedInput' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Akita.TraceFold.Plan.exists_mem_combinedInput

/--
info: 'VanishingCheck.DigitRange.Fusion.lifted_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VanishingCheck.DigitRange.Fusion.lifted_perfectlyComplete

private instance : Fact (Nat.Prime 97) := ⟨by decide⟩
private abbrev F := ZMod 97

private def digit : Encoding := ⟨8, 1, by decide⟩

private def shape : Shape where
  a := 2
  b := 1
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

private def poly (e : ℕ) (c d : F) : Native 97 e :=
  Rq.mk (powTwoCyclotomic e) (CPolynomial.C c + CPolynomial.C d * CPolynomial.X)

private def data : Instance 97 shape where
  challenge _ := poly 2 0 1
  position _ := 1
  A _ _ := 1
  B _ _ := 1
  D _ _ := 1
  outer s _ := if s.val = 0 then poly 1 0 1 else poly 1 2 3
  opening _ := poly 1 2 4

private def plan : Plan 97 shape F 6 3 where
  inst := data
  opening := {
    block := fun i ↦ (i.val : F) + 1
    basis := fun _ ↦ 1
    scale := 2
    scale_ne := by decide
    value := 28
  }
  quotient _ := digit
  space := by decide
  slots := by decide

private def table (x : Cube 6) : F :=
  match (finFunctionFinEquiv x).val with
  | 0 => -1
  | 1 | 8 | 20 => 2
  | 2 | 13 | 25 => 3
  | 7 | 19 | 28 => 1
  | 32 => -1
  | _ => 0

private def bump (n : ℕ) : Cube 6 → F := table + cell 97 6 n

example : plan.Holds (RingHom.id F) table ↔ plan.Holds (RingHom.id F) (bump 28) := by
  apply plan.holds_iff_of_samePrefix
  intro x hx
  change (finFunctionFinEquiv x).val < 28 at hx
  simp [bump, cell, ne_of_lt hx]

private def ringChecks (w : Cube 6 → F) : List (ℕ × ℕ × Bool) :=
  (List.finRange shape.ringCount).map fun i ↦
    let r := data.equations (k := 6) i
    let e := r.atTable w
    (e.width, e.degree, decide ((dot r.coeff e.z).val = r.target.val))

/-- info: [(4, 4, true), (4, 4, true), (4, 2, true), (4, 2, true), (6, 2, true)] -/
#guard_msgs in
#eval ringChecks table

/-- info: [(4, 4, false), (4, 4, true), (4, 2, true), (4, 2, true), (6, 2, false)] -/
#guard_msgs in
#eval ringChecks (bump 7)

/-- info: [(4, 4, true), (4, 4, true), (4, 2, true), (4, 2, true), (6, 2, true)] -/
#guard_msgs in
#eval ringChecks (bump 28)

private def residuals (a : F) (w : Cube 6 → F) : List ℕ :=
  (List.finRange 8).map fun j ↦
    ((plan.rows (RingHom.id F) a (finFunctionFinEquiv.symm j)).residual w).val

/-- info: [28, 32, 36, 38, 40, 42] -/
#guard_msgs in
#eval (List.range 6).map (shape.quotientOffset (fun _ ↦ digit))

/-- info: [0, 0, 0, 0, 0, 0, 0, 0] -/
#guard_msgs in
#eval residuals 2 table

/- A response edit hits both full-ring equations. Editing a partial hits the fold,
opening and scalar rows. Editing the next slice leaves the first outer row unchanged.
The remaining edits hit the five quotient segments and the first unused cell. -/

/-- info: [[96, 1, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 2, 2, 0, 0], [0, 95, 0, 1, 0, 0, 0, 0],
  [80, 0, 0, 0, 0, 0, 0, 0], [0, 80, 0, 0, 0, 0, 0, 0], [0, 0, 92, 0, 0, 0, 0, 0],
  [0, 0, 0, 92, 0, 0, 0, 0], [0, 0, 0, 0, 92, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]
-/
#guard_msgs (whitespace := lax) in
#eval [0, 7, 20, 28, 32, 36, 38, 40, 42].map fun i ↦ residuals 2 (bump i)

/- Using the fold sign for the inner quotient changes −1 to 1. Only row (114) fails. -/
/-- info: [0, 63, 0, 0, 0, 0, 0, 0] -/
#guard_msgs in
#eval residuals 2 (bump 32 + cell 97 6 32)

/- A wrong first quotient disappears at a root of X⁴ + 1. -/
/--
info: [0, 0, 0, 0, 0, 0, 0, 0]
-/
#guard_msgs in
#eval residuals 33 (bump 28)

private theorem badScalar : ¬ plan.opening.Holds (RingHom.id F) (0 : Cube 6 → F) := by
  intro hs
  rw [← Opening.scalar_iff] at hs
  unfold Row.residual at hs
  change dotProduct (0 : Cube 6 → F) _ - (28 : F) = 0 at hs
  rw [zero_dotProduct] at hs
  exact (by decide : (0 : F) - 28 ≠ 0) hs

private theorem bad : ¬ plan.Holds (RingHom.id F) 0 := fun h ↦ badScalar h.2

example :
    Pr{let (a, τ) ← challenges F 3}[
      (batch (plan.rows (RingHom.id F) a) τ).residual 0 = 0] ≤ (3 : ℝ≥0∞) / 97 := by
  simpa [ZMod.card] using plan.prEvent_batch_le_of_scalar (RingHom.id F) badScalar

private theorem batch_bound (p : Plan 97 shape F 6 3) (hbad : ¬ p.Holds (RingHom.id F) 0) :
    Pr{let (a, τ) ← challenges F 3}[
      (batch (p.rows (RingHom.id F) a) τ).residual 0 = 0] ≤ (10 : ℝ≥0∞) / 97 := by
  refine (p.prEvent_batch_le (RingHom.id F) hbad).trans_eq ?_
  rw [ZMod.card]
  change ((10 : ℕ) : ℝ≥0∞) / 97 = 10 / 97
  norm_num

open VanishingCheck.DigitRange Interactive Interaction OracleComp

private theorem verifier_bound (p : Plan 97 shape F 6 3) (hbad : ¬ p.Holds (RingHom.id F) 0)
    {T : OracleTranscript (liftedProtocolSpec F 3 (∅ : Finset (Cube 6)) .b8) → Type}
    (prover : OracleProverStrategy unifSpec _ T) :
    let oracle := StatefulOracle.fresh
      (challengeSpec oracleRoles (liftedProtocolSpec F 3 (∅ : Finset (Cube 6)) .b8))
    let verifier := Choreo.oracleVerifier (lifted (p.rows (RingHom.id F)) ∅ .b8)
    Pr{let ⟨_, _, decision⟩ ← oracle.experiment (verifier.run () (0 : Cube 6 → F) prover)}[
      ∃ out, decision = some out ∧ out ∈ output F 6] ≤ (59 : ℝ≥0∞) / 97 := by
  intro oracle verifier
  let : MeasurableSpace (Outcome oracleRoles (liftedProtocolSpec F 3 (∅ : Finset (Cube 6)) .b8)
      T (OracleVerifier.Output (Claim F 6) (Reduction.table F 6))) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  refine ((verifier.nonAdaptiveSoundness_iff oracle _ _ _).mp
    (p.nonAdaptiveSoundness (RingHom.id F) ∅ .b8) T ((), (0 : Cube 6 → F))
    (fun h ↦ hbad ((p.mem_foldInput_iff (RingHom.id F) 0).mp h)) prover).trans_eq ?_
  rw [ZMod.card, Reduction.numerator_eq]
  change ((59 : ℕ) : ℝ≥0∞) / 97 = 59 / 97
  norm_num

example := batch_bound plan bad
example := @verifier_bound plan bad

private def two : Shape :=
  { shape with
    source := ⟨4, 2, by decide⟩
    response := ⟨8, 2, by decide⟩
    opening := ⟨4, 2, by decide⟩
    d := 0
    opening_le := by decide }

private def indexTable (x : Cube 7) : F := (finFunctionFinEquiv x).val

private def coeffs {e : ℕ} (v : Column 97 7 e) : List ℕ :=
  (List.range (2 ^ e)).map fun j ↦ ((read v indexTable).val.coeff j).val

/-- info: [[7, 16, 25, 34], [27, 37, 47, 57], [54, 59, 74, 79], [0, 0], [58, 59], [28]] -/
#guard_msgs in
#eval [coeffs (responseRead two ⟨1, by decide⟩), coeffs (partialRead two 1),
  coeffs (innerRead two 0 1), coeffs (outerRead two ⟨0, by decide⟩ ⟨5, by decide⟩),
  coeffs (outerRead two ⟨1, by decide⟩ ⟨5, by decide⟩),
  coeffs (openingRead two ⟨12, by decide⟩)]

/- Source digits (1, 1) and (−1, 1) give 5 and 3 in base 4. Weights 2 and −1
give the partial 7. Summing all four response entries gives the inner image 2. -/
private def pairShape : Shape :=
  { shape with
    a := 0, b := 0, d := 0, outer_le := by decide, opening_le := by decide
    blocks := 1, positions := 2, sliceBits := 0, slices_le := by decide
    source := ⟨4, 2, by decide⟩, opening := ⟨16, 1, by decide⟩ }

private def pairPlan : Plan 97 pairShape F 4 3 where
  inst := {
    challenge := fun _ ↦ 1
    position := fun i ↦ if i.val = 0 then 2 else -1
    A := fun _ _ ↦ 1
    B := fun _ _ ↦ 1
    D := fun _ _ ↦ 1
    outer := fun _ _ ↦ 2
    opening := fun _ ↦ 7
  }
  opening := ⟨fun _ ↦ 1, fun _ ↦ 1, 1, by decide, 7⟩
  quotient _ := digit
  space := by decide
  slots := by decide

private def pairTable (x : Cube 4) : F :=
  match (finFunctionFinEquiv x).val with
  | 0 | 1 | 3 => 1
  | 2 => -1
  | 4 => 7
  | 5 => 2
  | _ => 0

private def pairChecks (w : Cube 4 → F) : List Bool × List ℕ :=
  let checks := (List.finRange pairShape.ringCount).map fun i ↦
    let r := pairPlan.inst.equations (k := 4) i
    decide ((dot r.coeff (r.atTable w).z).val = r.target.val)
  let residual := (List.finRange 8).map fun j ↦
    ((pairPlan.rows (RingHom.id F) 2 (finFunctionFinEquiv.symm j)).residual w).val
  (checks, residual)

/-- info: ([true, true, true, true], [0, 0, 0, 0, 0, 0, 0, 0]) -/
#guard_msgs in
#eval pairChecks pairTable

/- Moving one unit from the low to the high digit adds 2 · (4 − 1) to the
weighted response. Its unweighted sum and the other four equations stay fixed. -/
/-- info: ([false, true, true, true], [91, 0, 0, 0, 0, 0, 0, 0]) -/
#guard_msgs in
#eval pairChecks (pairTable - cell 97 4 0 + cell 97 4 1)

private def zeroPlan : Plan 97 shape F 6 3 :=
  { plan with
    inst := { data with outer := 0, opening := 0 }
    opening := { plan.opening with value := 0 } }

private theorem read_zero {e : ℕ} (v : Column 97 6 e) :
    read v 0 = 0 := by
  apply Subtype.ext
  apply CPolynomial.toPoly_injective
  rw [Akita.TraceFold.read, ← decode_readRq, Rq.zero_val, CPolynomial.toPoly_zero]
  simp [decode]

private theorem good : zeroPlan.Holds (RingHom.id F) 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [read_zero, dot, matVecMul]
  · simp [read_zero, dot, matVecMul]
  · intro s
    funext i
    simp [read_zero, matVecMul, dot, zeroPlan]
  · funext i
    simp [read_zero, matVecMul, dot, zeroPlan]
  · rw [← Opening.scalar_iff]
    unfold Row.residual
    change dotProduct (0 : Cube 6 → F) _ - (0 : F) = 0
    rw [zero_dotProduct, sub_zero]

example : ∃ w : Cube 6 → F, SamePrefix shape 0 w ∧ zeroPlan.Honest w ∧
    ∀ a τ, (batch (zeroPlan.rows (RingHom.id F) a) τ).residual w = 0 :=
  zeroPlan.exists_complete (RingHom.id F) good

private def wrongOuter : Plan 97 shape F 6 3 :=
  { zeroPlan with
    inst := { zeroPlan.inst with outer := fun s _ ↦ if s.val = 0 then 1 else 0 } }

example : wrongOuter.opening.Holds (RingHom.id F) (0 : Cube 6 → F) := good.2

private theorem badOuter : ¬ wrongOuter.Holds (RingHom.id F) 0 := by
  intro h
  have ho : (0 : Native 97 shape.b) = 1 := by
    simpa [wrongOuter, read_zero, matVecMul, dot] using
      congrFun (h.1.outer ⟨0, by decide⟩) ⟨0, by decide⟩
  have hc : (0 : Native 97 shape.b).val.toPoly = (1 : Native 97 shape.b).val.toPoly :=
    congrArg (fun r : Native 97 shape.b ↦ r.val.toPoly) ho
  rw [Rq.zero_val, Rq.one_val _ (by rw [powTwoCyclotomic_natDegree]; decide),
    CPolynomial.toPoly_zero, CPolynomial.toPoly_one] at hc
  exact zero_ne_one hc

example := batch_bound wrongOuter badOuter
example := @verifier_bound wrongOuter badOuter

/-- Use different radices for the two ring degrees and leave two cells for padding. -/
private def mixedPlan : Plan 97 shape F 6 3 :=
  { zeroPlan with
    quotient := fun i ↦ if i.val < 2 then ⟨16, 2, by decide⟩ else ⟨8, 3, by decide⟩
    space := by decide }

example {v : Cube 6 → F} (hv : SamePrefix shape 0 v) :
    ∃ w, SamePrefix shape v w ∧ mixedPlan.Honest w ∧ (∀ t, Balanced .b16 (w t)) ∧
      (∀ t, 62 ≤ (finFunctionFinEquiv t).val → w t = 0) ∧
      ∀ a τ,
        let z := batch (mixedPlan.rows (RingHom.id F) a) τ
        ((), w) ∈ combinedInput z.weight ∅ z.target .b16 := by
  have h : mixedPlan.Holds (RingHom.id F) v :=
    (mixedPlan.holds_iff_of_samePrefix _ hv).mp good
  have hw (t) (ht : (finFunctionFinEquiv t).val < shape.quotientStart) : Balanced .b16 (v t) := by
    rw [← hv t ht]
    exact ⟨0, by decide, Or.inl rfl⟩
  obtain ⟨w, hp, hh, hb, hz, hr⟩ := mixedPlan.exists_balanced_complete
    (RingHom.id F) .b16 h hw (by decide) (by decide)
  exact ⟨w, hp, hh, hb, hz, fun a τ ↦ ⟨hb, sub_eq_zero.mp (hr a τ), by simp⟩⟩

namespace Small

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- The test field distinguishes the residues of 2 and −2. -/
private abbrev B := ZMod 5
/-- Two base-four digits suffice for every residue in the test field. -/
private def enc : Encoding := ⟨4, 2, by decide⟩

/-- info: [[0, 0], [1, 0], [3, 1], [3, 0], [4, 0]] -/
#guard_msgs in
#eval (List.range 5).map fun i ↦ (List.finRange enc.depth.val).map fun u ↦
  ((enc.decomposition (q := 5) (by decide)).digit i u).val

example : ∀ u, Balanced .b4 ((enc.decomposition (q := 5) (by decide)).digit 2 u) :=
  enc.digit_balanced (by decide) (by decide) 2

/-- The main prefix uses one digit per coefficient, unlike the quotient suffix. -/
private def single : Encoding := ⟨4, 1, by decide⟩

/-- One block and one position in each of the three degree-two rings. -/
private def small : Shape where
  a := 1
  b := 1
  d := 1
  outer_le := by decide
  opening_le := by decide
  blocks := 1
  positions := 1
  sliceBits := 0
  slices_le := by decide
  nA := 1
  nB := 1
  nD := 1
  source := single
  response := single
  opening := single

/-- The class of `X` in the quadratic ring with `X² = −1`. -/
private def gen : Native 5 1 := Rq.mk (powTwoCyclotomic 1) CPolynomial.X

/-- The opening matrix and partial multiply to `2X²`, so the honest quotient is 2. -/
private def examplePlan : Plan 5 small B 5 3 where
  inst := {
    challenge := fun _ ↦ 0
    position := fun _ ↦ 1
    A := fun _ _ ↦ 1
    B := fun _ _ ↦ 1
    D := fun _ _ ↦ -(gen + gen)
    outer := fun _ _ ↦ gen
    opening := fun _ ↦ -2
  }
  opening := ⟨fun _ ↦ 1, fun _ ↦ 1, 1, one_ne_zero, -1⟩
  quotient _ := enc
  space := by decide
  slots := by decide

/-- A valid main prefix followed by out-of-range digits, including in the padding. -/
private def inputTable (x : Cube 5) : B :=
  match (finFunctionFinEquiv x).val with
  | 3 => -1
  | 5 => 1
  | n => if n < small.quotientStart then 0 else 2

/-- The binary check selects the negative digit of the main prefix. -/
private def support : Finset (Cube 5) := {finFunctionFinEquiv.symm 3}

private theorem holds : examplePlan.Holds (RingHom.id B) inputTable := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro s
    funext j
    revert s j
    decide +kernel
  · funext j
    revert j
    decide +kernel
  · unfold Opening.Holds
    decide +kernel

example (m : Cube 5 → B) (v : B) : ((), inputTable) ∉ combinedInput m support v .b4 := by
  intro h
  have hb := h.1 (finFunctionFinEquiv.symm 31)
  rw [← VanishingCheck.DigitRange.residual_eq_zero_iff] at hb
  exact (by decide +kernel : VanishingCheck.DigitRange.residual .b4
    (inputTable (finFunctionFinEquiv.symm 31)) ≠ 0) hb

private theorem completed : ∃ w, SamePrefix small inputTable w ∧ examplePlan.Honest w ∧
    w (finFunctionFinEquiv.symm 31) = 0 ∧
    ∀ a τ, let z := batch (examplePlan.rows (RingHom.id B) a) τ
           ((), w) ∈ combinedInput z.weight support z.target .b4 := by
  have hw (t) (ht : (finFunctionFinEquiv t).val < small.quotientStart) :
      Balanced .b4 (inputTable t) := by
    rw [← VanishingCheck.DigitRange.residual_eq_zero_iff]
    revert t
    decide +kernel
  obtain ⟨w, hp, hh, hz, hc⟩ := examplePlan.exists_mem_combinedInput (RingHom.id B)
    .b4 support holds hw (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel)
  exact ⟨w, hp, hh, hz _ (by rw [Equiv.apply_symm_apply]; decide), hc⟩

example : ∃ w, SamePrefix small inputTable w ∧ examplePlan.Honest w ∧
    Interactive.Choreo.PerfectlyComplete
      (lifted (examplePlan.rows (RingHom.id B)) support .b4)
      ({((), w)} : Set (Unit × (Cube 5 → B))).unitRelation (output B 5).unitRelation := by
  obtain ⟨w, hp, hh, _, hc⟩ := completed
  refine ⟨w, hp, hh, ?_⟩
  intro x u hx
  have hx' : x = ((), w) := hx
  subst x
  exact lifted_perfectlyComplete _ _ _ _ u hc

end Small
end TraceFoldTest
