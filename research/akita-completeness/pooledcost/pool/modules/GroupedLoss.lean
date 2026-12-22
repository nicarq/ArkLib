import Pool.AffineMaskRows

namespace PooledCost.GroupedLoss

open Module Finset

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem shared (A B C D : Submodule F V) (left : D ≤ A) (right : D ≤ B) :
    finrank F (A ⊔ B ⊔ C : Submodule F V) + finrank F D ≤
    finrank F A + finrank F B + finrank F C := by
  have h := Submodule.finrank_mono (le_inf left right)
  have one := Submodule.finrank_sup_add_finrank_inf_eq A B
  have two := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ B) C
  omega

theorem mixture (d₀ d₁ d₂ d₃ d₄ total full a b c : ℕ)
    (budget : d₀+d₁+d₂+d₃+d₄ ≤ total)
    (base : full ≤ d₀)
    (first : a ≤ 2*d₂+d₃)
    (second : b ≤ d₁+2*d₃)
    (third : c+d₃ ≤ d₁+d₂+d₄) :
    7*full+2*a+4*b+3*c ≤ 7*total := by omega

variable {I : Type} [DecidableEq I]

def price (g target bits n : ℕ) : ℕ :=
  if 2*bits ≤ 100*n then g-target else 0

theorem select (U : Finset I) (cost : Finset I → ℕ)
    (g scale bits : ℕ) (target : ℕ → ℕ)
    (monotone : Monotone cost)
    (budget : cost U < ∑ j ∈ range U.card, scale * price g (target (j+1)) bits (j+1)) :
    ∃ S ⊆ U, S.Nonempty ∧ 2*bits ≤ 100*S.card ∧
      ∀ i ∈ S, ∀ r : ℕ, scale*g + cost (S.erase i) ≤ r + cost S →
        scale * target S.card ≤ r := by
  obtain ⟨S, sub, ne, h⟩ := AffineMaskRows.rows cost
    (fun n => scale * price g (target n) bits n) U budget
  have mono : ∀ i ∈ S, cost (S.erase i) ≤ cost S :=
    fun i _ => monotone (erase_subset i S)
  obtain ⟨i, hi⟩ := ne
  have test := h i hi
  have bound : 2*bits ≤ 100*S.card := by
    by_contra! large
    rw [price, ite_eq_right (by omega), mul_zero] at test
    exact (mono i hi).not_gt test
  refine ⟨S, sub, ⟨i, hi⟩, bound, ?_⟩
  intro j hj r hr
  have small := h j hj
  rw [price, ite_eq_left bound, Nat.mul_sub] at small
  have := mono j hj
  omega

end PooledCost.GroupedLoss
