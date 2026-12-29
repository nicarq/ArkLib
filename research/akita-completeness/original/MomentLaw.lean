import DrawLaw

open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

abbrev EarlyDraw := Tape × Points × Attempt 0 × Attempt 1

def afterOne (f : Coefficients) (r : Query) (d : EarlyDraw) : Option Vector := do
  let m₀ ← trial (native f) d.2.2.1
  let x₁ := next d.1 (level 0) (extend r) (native f) m₀
  let m₁ ← trial x₁ d.2.2.2
  some (next d.1 (level 1) (extend (d.2.1 0)) x₁ m₁)

def addAttempt : EarlyDraw × Attempt 2 ≃ FreshDraw where
  toFun d := (d.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2, d.2)
  invFun d := ((d.1, d.2.1, d.2.2.1, d.2.2.2.1), d.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem beforeOpening_addAttempt (f : Coefficients) (r : Query)
    (d : EarlyDraw) (a : Attempt 2) :
    beforeOpening f r (addAttempt (d, a)) = (do
      let x ← afterOne f r d
      let m ← trial x a
      some ⟨d.1, x, m⟩) := by
  simp [beforeOpening, addAttempt, afterOne]
  cases trial (native f) d.2.2.1 with
  | none => rfl
  | some m =>
    simp
    cases trial (next d.1 (level 0) (extend r) (native f) m) d.2.2.2 <;> rfl

def prefixMean (f : Coefficients) (r : Query) (g : Tape → Vector → ℝ) :=
  mean fun d : EarlyDraw => paid (g d.1) (afterOne f r d)

theorem prefixMean_add (f : Coefficients) (r : Query) (g h : Tape → Vector → ℝ) :
    prefixMean f r (fun u x => g u x + h u x) = prefixMean f r g + prefixMean f r h := by
  unfold prefixMean
  rw [← mean_add]
  apply congrArg mean
  funext d
  cases afterOne f r d <;> simp [paid]

abbrev Majorant := Tape → Vector → Attempt 2 → ℝ

def boundsThird (f : Coefficients) (r : Query) (g : Majorant) (E : DrawTest) : Prop :=
  ∀ (d : EarlyDraw) x, afterOne f r d = some x → ∀ a, 0 ≤ g d.1 x a ∧
    ∀ m, trial x a = some m → ∀ p,
      ¬ E (addAttempt (d, a)) ⟨d.1, x, m⟩ p →
      admission 3 (BeforeOpening.output ⟨d.1, x, m⟩ p) < 1 / 40 → 1 ≤ g d.1 x a

theorem split_draw (F : FreshDraw → ℝ) :
    mean F = mean (fun d : EarlyDraw => mean fun a => F (addAttempt (d, a))) := by
  rw [mean_reindex addAttempt, mean_prod_left]

theorem prefix_majorant (f : Coefficients) (r : Query) (g : Majorant) (E : DrawTest)
    (good : boundsThird f r g E) :
    0.992 * exceptional f r 3 ≤
      prefixMean f r (fun u x => mean (g u x)) + drawMass f r E := by
  let : Nonempty Endpoint := ⟨fun _ _ => ⟨0, by decide⟩⟩
  apply (fresh_exceptional f r).trans
  unfold drawMass prefixMean
  rw [split_draw, split_draw,
    ← mean_add]
  apply mean_mono
  intro d
  simp only [beforeOpening_addAttempt]
  cases h : afterOne f r d with
  | none => simp [paid, mean_const]
  | some x =>
    simp [paid]
    rw [← mean_add]
    apply mean_mono
    intro a
    have ha := good d x h a
    rw [← mean_const (α := Endpoint) (g _ _ a), ← mean_add]
    apply mean_mono
    intro p
    cases hm : trial x a with
    | none => simpa [paid, hm] using ha.1
    | some m =>
      have ht := ha.2 m hm p
      have hn := ha.1
      simp [flag]
      split_ifs <;> grind


def withBase (B : Tape → Vector → Prop) (g : Majorant) : Majorant :=
  fun u x a => if B u x then g u x a else 1

def prefixMiss (f : Coefficients) (r : Query) (B : Tape → Vector → Prop) :=
  prefixMean f r (fun u x => flag (¬B u x))

def prefixIntegral (f : Coefficients) (r : Query) (B : Tape → Vector → Prop)
    (g : Majorant) :=
  prefixMean f r (fun u x => if B u x then mean (g u x) else 0)

theorem withBase_mean (f : Coefficients) (r : Query) (B : Tape → Vector → Prop)
    (g : Majorant) :
    prefixMean f r (fun u x => mean (withBase B g u x)) =
      prefixMiss f r B + prefixIntegral f r B g := by
  unfold prefixMiss prefixIntegral
  rw [← prefixMean_add]
  apply congrArg (prefixMean f r)
  funext u x
  unfold withBase
  by_cases h : B u x <;> simp [h, flag, mean_const]

theorem third_of_moment (f : Coefficients) (r : Query) (B : Tape → Vector → Prop)
    (g : Majorant) (E : DrawTest)
    (transfer : boundsThird f r (withBase B g) E)
    {b m : ℝ}
    (base : prefixMiss f r B ≤ b / 2 ^ 136)
    (integral : prefixIntegral f r B g ≤ m / 2 ^ 136)
    (excluded : drawMass f r E ≤ 0.004 / 2 ^ 136)
    (budget : b + m ≤ 0.988) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  have h := prefix_majorant f r _ _ transfer
  rw [withBase_mean] at h
  linarith only [h, base, integral, excluded, budget]

end AkitaOriginal.Stock
