import MomentLaw

open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

abbrev JointTest := Tape → Vector → Attempt 2 → Endpoint → ℝ

def jointCharge (f : Coefficients) (r : Query) (G : JointTest) :=
  prefixMean f r (fun t x => mean fun a => mean (G t x a))

def coversThird (f : Coefficients) (r : Query) (G : JointTest) : Prop :=
  ∀ (d : EarlyDraw) x, afterOne f r d = some x → ∀ a p, 0 ≤ G d.1 x a p ∧
    ∀ m, trial x a = some m →
      admission 3 (BeforeOpening.output ⟨d.1, x, m⟩ p) < 1 / 40 → 1 ≤ G d.1 x a p

theorem joint_majorant (f : Coefficients) (r : Query) (G : JointTest)
    (ht : coversThird f r G) :
    0.992 * exceptional f r 3 ≤ jointCharge f r G := by
  refine (fresh_exceptional f r).trans ?_
  unfold drawMass jointCharge prefixMean
  rw [split_draw]
  apply mean_mono
  intro d
  simp only [beforeOpening_addAttempt]
  cases h : afterOne f r d with
  | none => simp [paid, mean]
  | some x =>
    simp only [paid, Option.bind_eq_bind, Option.bind_some]
    apply mean_mono
    intro a
    apply mean_mono
    intro p
    obtain ⟨hg, hm⟩ := ht d x h a p
    cases ha : trial x a with
    | none => exact hg
    | some m =>
      have hgood := hm m ha
      simp [flag]
      split_ifs <;> grind

theorem third_of_joint (f : Coefficients) (r : Query) (G : JointTest)
    (ht : coversThird f r G)
    (h : jointCharge f r G ≤ 0.992 / 2 ^ 136) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  linarith only [(joint_majorant f r G ht).trans h]

end AkitaOriginal.Stock
