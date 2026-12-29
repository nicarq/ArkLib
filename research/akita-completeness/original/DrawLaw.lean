import EndpointLaw

open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

def atFloor (x : Vector) : Prop := 1 / 40 ≤ admission 3 x

theorem exceptional_as_output (f : Coefficients) (r : Query) :
    exceptional f r 3 = outputMean f r 3 (outsideTest atFloor) := by
  unfold exceptional score outputMean
  refine congrArg (@mean Coins _) (funext fun ω => ?_)
  rw [show (3 : Fin 7).val = 3 from rfl]
  cases reached f r ω 3 with
  | none => norm_num [paid]
  | some x =>
    simp only [paid, outsideTest, atFloor]
    split_ifs <;> grind

def drawMass (f : Coefficients) (r : Query)
    (E : FreshDraw → BeforeOpening → Endpoint → Prop) :=
  mean fun d => mean fun p =>
    paid (fun b => flag (E d b p)) (beforeOpening f r d)

def drawMiss (f : Coefficients) (r : Query) (A : FreshDraw → BeforeOpening → Prop) :=
  mean fun d => paid (fun b => flag (¬A d b)) (beforeOpening f r d)

theorem fresh_exceptional (f : Coefficients) (r : Query) :
    0.992 * exceptional f r 3 ≤
    drawMass f r (fun _ b p => admission 3 (b.output p) < 1 / 40) := by
  rw [exceptional_as_output]
  have ht : PositiveTest (outsideTest atFloor) := by
    intro u p x
    unfold outsideTest
    split <;> simp
  apply (third_output f r _ ht).trans
  rw [conditional_endpoint]
  unfold drawMass
  apply mean_mono
  intro d
  apply mean_mono
  intro p
  unfold beforeMiss
  cases beforeOpening f r d with
  | none => simp [paid]
  | some b =>
    simp only [paid, miss, atFloor, flag]
    split_ifs <;> grind

abbrev DrawTest := FreshDraw → BeforeOpening → Endpoint → Prop

theorem draw_bound (f : Coefficients) (r : Query)
    (A : FreshDraw → BeforeOpening → Prop) (P E O : DrawTest)
    (step : ∀ d b, beforeOpening f r d = some b →
      ∀ p, A d b → ¬E d b p → ¬O d b p → P d b p) :
    0.992 * exceptional f r 3 ≤
      drawMiss f r A + drawMass f r E + drawMass f r O +
        drawMass f r (fun d b p => P d b p ∧ admission 3 (b.output p) < 1 / 40) := by
  let : Nonempty Endpoint := ⟨fun _ _ => ⟨0, by decide⟩⟩
  apply (fresh_exceptional f r).trans
  unfold drawMass drawMiss
  rw [← mean_add, ← mean_add, ← mean_add]
  apply mean_mono
  intro d
  rw [← mean_const (α := Endpoint) (paid _ _), ← mean_add, ← mean_add, ← mean_add]
  apply mean_mono
  intro p
  cases he : beforeOpening f r d with
  | none => simp [paid]
  | some b =>
    have h := step d b he p
    simp only [paid, flag]
    split_ifs <;> norm_num
    grind

theorem third_of_draw (f : Coefficients) (r : Query)
    (A : FreshDraw → BeforeOpening → Prop) (P E O : DrawTest)
    (step : ∀ d b, beforeOpening f r d = some b →
      ∀ p, A d b → ¬E d b p → ¬O d b p → P d b p)
    (ordinary : drawMiss f r A ≤ 0.967 / 2 ^ 136)
    (images : drawMass f r E ≤ 0.004 / 2 ^ 136)
    (opening : drawMass f r O ≤ 0.0125 / 2 ^ 136)
    (covered : drawMass f r (fun d b p => P d b p ∧
      admission 3 (b.output p) < 1 / 40) ≤ 1 / 2 ^ 143) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  have hb := (draw_bound f r A P E O step).trans
    (add_le_add (add_le_add (add_le_add ordinary images) opening) covered)
  linarith only [hb]

theorem third_of_scores {ι : Type} (f : Coefficients) (r : Query)
    (price : ι → FreshDraw → BeforeOpening → ℝ) (P E O : DrawTest)
    (transfer : ∀ d b, beforeOpening f r d = some b → ∀ p, ¬E d b p → ¬O d b p →
      ∀ j, price j d b ≤ 39 / 40 → P d b p)
    (ordinary : drawMiss f r (fun d b => ∃ j, price j d b ≤ 39 / 40) ≤
      0.975 / 2 ^ 136)
    (auxiliary : drawMass f r E ≤ 0.005 / 2 ^ 136)
    (opening : drawMass f r O ≤ 0.004 / 2 ^ 136)
    (covered : drawMass f r (fun d b p => P d b p ∧
      admission 3 (b.output p) < 1 / 40) ≤ 1 / 2 ^ 143) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  let A := fun d b => ∃ j, price j d b ≤ 39 / 40
  have hb := draw_bound f r A P E O (by
    rintro d b hd p ⟨j, hj⟩ he ho
    exact transfer d b hd p he ho j hj)
  have h := hb.trans (add_le_add (add_le_add (add_le_add ordinary auxiliary) opening) covered)
  linarith only [h]

end AkitaOriginal.Stock
