import Pool.WidthRank
import Mathlib.Tactic.Linarith

namespace PooledCost.JointProjection

open Module

variable {F E A : Type} [Field F] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E] [AddCommGroup A] [Module F A]

theorem compatible (S T V : Submodule F E) (forget : E →ₗ[F] A)
    (hS : S ≤ V) (hT : T ≤ V) (zero : S ≤ LinearMap.ker forget) :
    finrank F S + finrank F (T.map forget) ≤ finrank F V := by
  have rank := WidthRank.restricted V forget
  have ker := Submodule.finrank_mono (le_inf hS zero)
  have proj := Submodule.finrank_mono (Submodule.map_mono (f := forget) hT)
  omega

theorem mixed (D U w₁ w₂ w₃ v₁ v₂ v₃ t : ℕ)
    (sum : w₁+w₂+w₃ ≤ D) (sum' : v₁+v₂+v₃ ≤ U)
    (h₁ : (D < 3*w₁ ∧ U < 3*(v₁+t)) ∨ U+6*t < 3*v₁)
    (h₂ : (D < 3*w₂ ∧ U < 3*(v₂+t)) ∨ U+6*t < 3*v₂)
    (h₃ : (D < 3*w₃ ∧ U < 3*(v₃+t)) ∨ U+6*t < 3*v₃) : False := by
  omega

end PooledCost.JointProjection
