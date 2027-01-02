/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Commitments.Functional.Akita.PackedOpening
import ArkLib.Commitments.Functional.Akita.TraceWitness
import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Field

/-!
# A two-block evaluation-trace fold over the field of order five

The grid has blocks `(1, X)` and `(X, 0)`. The position weights `(2, 4)` give
partials `2 + 4X` and `2X`. The packing point 2 sends them to 1 and 4.
The block weights `(4, 2)` give target 2, so scale 3 gives scalar target 1.
Varying the packing coordinate p and block coordinate b changes the evaluation
to `2(1 + p - b)`. The runtime test checks six coordinate pairs at every nonzero scale.

Parts of this file were produced with OpenAI Codex.
-/

open Akita Akita.TraceFold ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open VanishingCheck.DigitRange.Fusion (Cube)

namespace ArkLibTest.PackedOpening

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- The coefficient and verifier field. -/
private abbrev F := ZMod 5
/-- The full ring of degree two. -/
private abbrev R := Native 5 1
/-- The fixed subring of scalar degree one. -/
private abbrev S := PackedScalar 5 1 0

/-- The constant polynomial of a natural number in the fixed subring. -/
private def constant (n : ℕ) : S := ⟨(n : R), by simp⟩
/-- Represent each base field element by its least nonnegative residue. -/
private def lift (a : F) : S := constant a.val
/-- Read the coefficient at degree zero. -/
private def coeff (a : S) : F := a.val.val.coeff 0

private theorem coeff_lift (a : F) : coeff (lift a) = a := by
  revert a
  decide +kernel

private theorem lift_surj : Function.Surjective lift := by
  have hinj : Function.Injective lift := Function.LeftInverse.injective coeff_lift
  apply ((Fintype.bijective_iff_injective_and_card lift).mpr ⟨hinj, ?_⟩).surjective
  rw [card_fixedSubring_eq 5 1 0 (by decide) (by decide)]
  simp

/-- The fixed subring has five elements. Each is constant, so its constant
coefficient gives a computable map to the verifier field. -/
private def project : S →+* F where
  toFun := coeff
  map_one' := by decide +kernel
  map_zero' := by decide +kernel
  map_add' a b := (Rq.coeffHom (primePowTwoModulus 5 1) 0).map_add a.val b.val
  map_mul' a b := by
    obtain ⟨c, rfl⟩ := lift_surj a
    have hc : (lift c).val = Rq.constRq (primePowTwoModulus 5 1) c := by
      fin_cases c <;> decide +kernel
    rw [coeff_lift]
    change ((lift c).val * b.val).val.coeff 0 = _
    have hd : (primePowTwoModulus 5 1).φ.natDegree = 2 ^ 1 := powTwoCyclotomic_natDegree 1
    rw [hc, Rq.constRq_mul_coeff _ (by rw [hd]; decide)]
    rfl

/-- A single slice with two base-four digits per opening coefficient. -/
private abbrev shape : Shape where
  a := 1
  b := 1
  d := 1
  outer_le := by decide
  opening_le := by decide
  blocks := 2
  positions := 2
  sliceBits := 0
  slices_le := by decide
  nA := 1
  nB := 1
  nD := 1
  source := ⟨4, 1, by decide⟩
  response := ⟨4, 1, by decide⟩
  opening := ⟨4, 2, by decide⟩

/-- Packing, position and block coordinates, in low-bit order. -/
private def point : PackedPoint 5 1 0 2 2 :=
  ⟨⟨by decide, by decide, 1, 1, rfl, by decide⟩, #v[constant 2], #v[constant 4], #v[constant 2]⟩

/-- The indeterminate modulo $X^2 + 1$. -/
private def X : R := Xpow (primePowTwoModulus 5 1) 1
/-- Two full blocks with no padding. -/
private def grid : Fin 2 → PolyVec R 2 := ![![1, X], ![X, 0]]

/-- The public matrices have all entries one. Only the evaluation target varies. -/
private def plan (target : F) : Plan 5 shape F 5 3 where
  inst := {
    challenge := ![1, 2]
    position := point.positionWeights
    A := fun _ _ ↦ 1
    B := fun _ _ ↦ 1
    D := fun _ _ ↦ 1
    outer := fun _ _ ↦ 1 + 2 * X
    opening := fun _ ↦ 2 + 3 * X
  }
  opening := Opening.ofPacked shape point project 3 (by decide) target
  quotient _ := ⟨4, 1, by decide⟩
  space := by decide
  slots := by decide

/-- The response starts at zero, the partials at four and the inner images at
twelve. Cell seven holds the high base-four digit of the first partial's X coefficient. -/
private def table (x : Cube 5) : F :=
  match (finFunctionFinEquiv x).val with
  | 0 | 3 | 7 | 12 | 13 | 17 => 1
  | 1 | 4 | 9 => 2
  | _ => 0

private theorem partials :
    ∀ i, read (partialRead shape i) table = dot point.positionWeights (grid i) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem target_eq : project ((point.toPackedShape.decode grid).eval point.point) = 2 := by
  refine (Opening.scalar_ofPacked_iff shape point project 3 (by decide) 2 (RingHom.id F)
    grid table partials).mp ?_
  decide +kernel

private theorem ringEquations : (plan 2).inst.Holds table := by
  constructor
  · decide +kernel
  · intro r
    fin_cases r
    decide +kernel
  · intro s
    funext r
    fin_cases s
    fin_cases r
    decide +kernel
  · funext r
    fin_cases r
    decide +kernel

example (t : F) : ((), table) ∈ (plan t).foldInput (RingHom.id F) ↔ t = 2 := by
  refine Iff.trans ((plan t).mem_foldInput_ofPacked_iff point project 3 (by decide) t
    (RingHom.id F) grid table rfl rfl partials) ?_
  change (plan 2).inst.Holds table ∧
    project ((point.toPackedShape.decode grid).eval point.point) = t ↔ t = 2
  rw [target_eq, eq_comm]
  exact and_iff_right ringEquations

open RingSwitching.Lift.Batching in
example : ∃ w', SamePrefix shape table w' ∧ (plan 2).Honest w' ∧
    ∀ a τ, (batch ((plan 2).rows (RingHom.id F) a) τ).residual
      ((RingHom.id F) ∘ w') = 0 := by
  apply (plan 2).exists_complete (RingHom.id F)
  apply ((plan 2).holds_ofPacked_iff point project 3 (by decide) 1 (RingHom.id F)
    grid table rfl rfl partials).mpr
  exact ⟨ringEquations, (congrArg (fun v : F ↦ 3 * v) target_eq).trans (by decide)⟩

/-- Extract the eight weights after the response prefix of this test grid. -/
private def weights {p : Shape} (o : Opening 5 p F) : List ℕ := (List.finRange 8).map fun i ↦
  let x := finFunctionFinEquiv.symm (⟨4 + i.val, by omega⟩ : Fin (2 ^ 5))
  ((o.scalar (RingHom.id F)).weight x).val

/-- info: [3, 4, 2, 1, 4, 2, 1, 3] -/
#guard_msgs in
#eval weights (plan 2).opening

/-- Splitting each partial into degree-one blocks puts the two digits of
each coefficient next to each other. -/
private abbrev splitShape : Shape := { shape with d := 0, opening_le := by decide }

/-- info: [3, 2, 4, 1, 4, 1, 2, 3] -/
#guard_msgs in
#eval weights (Opening.ofPacked splitShape point project 3 (by decide) 2)

/-- The four ring rows, the scalar row and three padding rows at the ring point `a`. -/
private def residuals (t a : F) (w : Cube 5 → F) : List ℕ :=
  (List.finRange 8).map fun j ↦
    (((plan t).rows (RingHom.id F) a (finFunctionFinEquiv.symm j)).residual w).val

/-- info: true -/
#guard_msgs in
#eval (List.finRange 5).all fun a ↦ residuals 2 a table == List.replicate 8 0

/-- info: [0, 0, 0, 0, 2, 0, 0, 0] -/
#guard_msgs in
#eval residuals 3 2 table

/-- info: [2, 0, 0, 3, 4, 0, 0, 0] -/
#guard_msgs in
#eval residuals 2 2 (table - cell 5 5 7)

/-- The second partial's coefficient of X moves from cell nine to cell ten
when we split at degree one. -/
private def splitTable : Cube 5 → F :=
  table - 2 • cell 5 5 9 + 2 • cell 5 5 10

example : ∀ i, read (partialRead splitShape i) splitTable =
    dot point.positionWeights (grid i) := by
  intro i
  fin_cases i <;> decide +kernel

/-- Zero outside the eight partial digits, for both opening layouts. -/
private def checkSupport {p : Shape} (o : Opening 5 p F) : IO Unit := do
  for j in List.finRange (2 ^ 5) do
    if j.val < 4 || 12 ≤ j.val then
      let x : Cube 5 := finFunctionFinEquiv.symm j
      unless (o.scalar (RingHom.id F)).weight x == 0 do
        throw <| IO.userError s!"unexpected scalar weight at {j.val}"

/-- Check a fused value directly, then increase the claim by one before scaling. -/
private def checkClaims : IO Unit := do
  checkSupport (plan 2).opening
  checkSupport (Opening.ofPacked splitShape point project 3 (by decide) 2)
  let pairs : List (ℕ × ℕ) := [(0, 1), (2, 2), (2, 3), (3, 2), (3, 3), (4, 2)]
  for (a, b) in pairs do
    let ρ := { point with pack := #v[constant a], block := #v[constant b] }
    let t : F := 2 * (1 + (a : F) - b)
    unless project (ρ.evalRow grid) == t do
      throw <| IO.userError s!"wrong packed evaluation at ({a}, {b})"
    for j in List.finRange 4 do
      let c : F := (j.val + 1 : ℕ)
      have hc : c ≠ 0 := by fin_cases j <;> decide +kernel
      let fused := Opening.ofPackedFused shape ρ project c hc (c * t)
      let split := Opening.ofPackedFused splitShape ρ project c hc (c * t)
      let wrong := Opening.ofPacked shape ρ project c hc (t + 1)
      unless (fused.scalar (RingHom.id F)).residual table == 0 &&
          (split.scalar (RingHom.id F)).residual splitTable == 0 &&
          (wrong.scalar (RingHom.id F)).residual table == -c do
        throw <| IO.userError s!"wrong scalar residual at ({a}, {b}) with scale {c.val}"

/-- The same two blocks padded to four. The extra coordinate 2 multiplies the
unscaled evaluation by `1 - 2`, so the fused target is 4 at scale 3. -/
private def padded : PackedPoint 5 1 0 2 2 :=
  ⟨⟨by decide, by decide, 1, 2, rfl, by decide⟩,
    point.pack, point.position, #v[constant 2, constant 2]⟩

/-- info: (3, 0) -/
#guard_msgs in
#eval ((project (padded.evalRow grid)).val,
  (((Opening.ofPackedFused shape padded project 3 (by decide) 4).scalar
    (RingHom.id F)).residual table).val)

/-- The quadratic scalar ring of this degree-four packing has 25 elements. -/
private abbrev extShape : Shape :=
  { shape with a := 2, outer_le := by decide, opening_le := by decide }

example (ρ : PackedPoint 5 2 1 2 2) (m : Fin 2 → PolyVec (Native 5 2) 2)
    (w : Cube 6 → F) (t : GaloisField 5 2)
    (h : ∀ i, read (partialRead extShape i) w = dot ρ.positionWeights (m i)) :
    ∃ e : PackedScalar 5 2 1 ≃+* GaloisField 5 2,
      let o := Opening.ofPacked extShape ρ e.toRingHom 1 one_ne_zero t
      (o.scalar (algebraMap F (GaloisField 5 2))).residual
        (algebraMap F (GaloisField 5 2) ∘ w) = 0 ↔
        e ((ρ.toPackedShape.decode m).eval ρ.point) = t := by
  obtain ⟨e⟩ := fixedSubringEquivGaloisField 5 (by decide) (α := 2) (κ := 1) (by decide)
  exact ⟨e, Opening.scalar_ofPacked_iff extShape ρ e.toRingHom 1 one_ne_zero t
    (algebraMap F (GaloisField 5 2)) m w h⟩

section

variable {q k s κ : ℕ} [Fact (Nat.Prime q)] {p : Shape} {E : Type} [Field E]

example (P : Plan q p E k s) (ρ : PackedPoint q p.a κ p.positions.val p.blocks.val)
    (ι : PackedScalar q p.a κ →+* E) (φ : ZMod q →+* E) (c t : E) (hc : c ≠ 0)
    (i : Fin p.blocks.val) (u : Fin p.opening.depth.val)
    (j : Fin (powTwoCyclotomic (R := ZMod q) p.a).φ.natDegree) :
    ∃ x : Cube k, (finFunctionFinEquiv x).val = p.partialIndex i u j ∧
      ((Opening.ofPackedFused p ρ ι c hc t).scalar φ).weight x =
        c * (ι (ρ.blockWeights i) * (p.opening.base : E) ^ u.val *
          ι (ρ.observe (Xpow (powTwoCyclotomic p.a) j.val))) := by
  have h : p.partialIndex i u j < 2 ^ k := by
    apply lt_of_lt_of_le _ P.space
    exact (p.partialIndex_mem i u j).2.trans_le
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  let x : Cube k := finFunctionFinEquiv.symm ⟨_, h⟩
  have hx : (finFunctionFinEquiv x).val = p.partialIndex i u j := by
    exact congrArg Fin.val (Equiv.apply_symm_apply _ _)
  exact ⟨x, hx, Opening.weight_ofPacked p ρ ι c hc t φ i u j x hx⟩

end

end ArkLibTest.PackedOpening

/-- Check the scalar row on both layouts at six packing and block coordinate pairs. -/
def main : IO Unit := ArkLibTest.PackedOpening.checkClaims
