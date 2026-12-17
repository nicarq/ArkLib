import Staircase

open MeasureTheory ProbabilityTheory

namespace AkitaInputs

structure ColumnLimit where
  fixed : ℝ
  edge : ℝ
  price : ℝ → ℝ
  increasing : Monotone price

noncomputable def ColumnLimit.capped (p : ColumnLimit) (z : ℝ) : ℝ :=
  p.price (min p.edge (p.fixed + z))

theorem ColumnLimit.monotone (p : ColumnLimit) : Monotone p.capped := by
  intro a b hab
  exact p.increasing (min_le_min le_rfl (add_le_add_right hab _))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def priced (p : ℕ → ColumnLimit) (digits : ℕ → Ω → ℝ) (i : ℕ) (x : Ω) : ℝ :=
  (p i).capped (digits i x)

theorem independentPrices (p : ℕ → ColumnLimit) (digits : ℕ → Ω → ℝ)
    (h : iIndepFun digits μ) : iIndepFun (priced p digits) μ :=
  h.comp (γ := fun _ => ℝ) (fun i => (p i).capped) (fun i => (p i).monotone.measurable)

def clipped (p : ℕ → ColumnLimit) (digits : ℕ → Ω → ℝ) (i : ℕ) : Set Ω :=
  {x | (p i).edge < (p i).fixed + digits i x}

theorem belowLimit (p : ColumnLimit) (z e rejection : ℝ) (matchEnergy : e ≤ p.fixed + z)
    (good : ¬ p.edge < p.fixed + z)
    (perColumn : e ≤ p.edge → 512*rejection ≤ p.price e) : 512*rejection ≤ p.capped z := by
  have he := le_of_not_gt good
  exact (perColumn (matchEnergy.trans he)).trans
    (p.increasing (le_min (matchEnergy.trans he) matchEnergy))

#print axioms independentPrices
#print axioms belowLimit

end AkitaInputs
