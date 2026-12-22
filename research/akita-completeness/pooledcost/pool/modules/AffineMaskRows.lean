import Pool.PointBox
import Pool.WidthRank
import Mathlib.Data.Finset.Card

namespace PooledCost.AffineMaskRows

open PrefixPhase
open scoped ComplexConjugate

variable {A : Type} [AddCommGroup A] [Fintype A]

def derivative (f : A → ℂ) (h x : A) : ℂ :=
  f (x + h) * conj (f x)

theorem square (p : A → ℝ) (uniform : ∀ a b, p a = p b) (f : A → ℂ) :
    power (avg p f) = ∑ h, p h * (avg p (derivative f h)).re := by
  rw [paired_average]
  simp only [avg, derivative, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun h x =>
    p h * (p x * ((f (x + h)).re * (f x).re + (f (x + h)).im * (f x).im)))]
  apply Finset.sum_congr rfl
  intro x _
  symm
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ ?_
  intro h
  change p h * (p x * ((f (x + h)).re * (f x).re + (f (x + h)).im * (f x).im)) =
    p (x + h) * p x * paired (f (x + h)) (f x)
  rw [uniform h (x+h), mul_assoc]
  rfl

theorem parallelogram (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1)
    (uniform : ∀ a b, p a = p b) (f tilt : A → ℂ)
    (linear : ∀ h, ∃ c : ℂ, power c = 1 ∧ ∀ x, derivative tilt h x = c) :
    power (avg p (fun x => f x * tilt x)) ^ 2 ≤
      ∑ h, p h * power (avg p (derivative f h)) := by
  let g := fun x => f x * tilt x
  rw [square p uniform]
  refine (real_average p (fun h => (avg p (derivative g h)).re) hp total).trans ?_
  apply Finset.sum_le_sum
  intro h _
  apply mul_le_mul_of_nonneg_left _ (hp h)
  obtain ⟨c, hc, step⟩ := linear h
  have factor (x : A) : derivative g h x = c * derivative f h x := by
    rw [← step x]
    simp only [derivative, g, map_mul]
    ring
  have equality : avg p (derivative g h) = c * avg p (derivative f h) := by
    apply Complex.ext <;>
      simp only [avg, factor, Complex.mul_re, Complex.mul_im, Finset.mul_sum, mul_sub,
        mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] <;>
      simp_rw [mul_left_comm (p _) c.re, mul_left_comm (p _) c.im]
  have bound : (avg p (derivative g h)).re ^ 2 ≤ power (avg p (derivative g h)) :=
    le_add_of_nonneg_right (sq_nonneg _)
  rw [equality, PointBox.multiply, hc, one_mul] at bound
  rwa [equality]

variable {I : Type} [DecidableEq I]

theorem rows (cost : Finset I → ℕ) (price : ℕ → ℕ) (U : Finset I)
    (budget : cost U < ∑ j ∈ Finset.range U.card, price (j+1)) :
    ∃ S ⊆ U, S.Nonempty ∧ ∀ i ∈ S, cost S < cost (S.erase i) + price S.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have nonempty : U.Nonempty := by
      by_contra empty
      rw [Finset.not_nonempty_iff_eq_empty.mp empty] at budget
      simp at budget
    by_cases ok : ∀ i ∈ U, cost U < cost (U.erase i) + price U.card
    · exact ⟨U, Finset.Subset.refl U, nonempty, ok⟩
    push Not at ok
    obtain ⟨i, hi, expensive⟩ := ok
    have size : U.card = (U.erase i).card + 1 :=
      (Finset.card_erase_add_one hi).symm
    rw [size, Finset.sum_range_succ] at budget
    rw [size] at expensive
    obtain ⟨S, sub, hS⟩ := ih (U.erase i) (Finset.erase_ssubset hi) (by omega)
    exact ⟨S, sub.trans (Finset.erase_subset _ _), hS⟩


theorem discrete (k d h w cap : ℕ)
    (bad : 10*cap ≤ 1280*k + 10*d + 32*(h-14) + 9) :
    min cap (min (w + (cap-128)) (2*w)) ≤ w*k + d + 4*(h-14) := by
  by_cases hk : k < 2
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
      simp only [mul_zero, mul_one] <;> omega
  · have lower := Nat.mul_le_mul_left w (show 2 ≤ k by omega)
    omega

open Module
variable {F V E W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

theorem eliminate (Γ : Submodule F V) (allRows : V →ₗ[F] E) (pivots : E →ₗ[F] W) :
    finrank F (Γ.map allRows) ≤ finrank F ((Γ.map allRows) ⊓ pivots.ker : Submodule F E) +
      finrank F W := by
  have bound := WidthRank.restricted (Γ.map allRows) pivots
  have le := Submodule.finrank_le ((Γ.map allRows).map pivots)
  omega

end PooledCost.AffineMaskRows
