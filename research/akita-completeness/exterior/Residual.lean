import Rotation

open Finset
namespace AkitaExterior

def penalty (b z d : ℝ) := b * ((max 0 (d + z))^2 - z^2)

theorem penaltyQuadratic {b z d : ℝ} (hd : 0 ≤ d+z) :
    penalty b z d = (2*b*z)*d+b*d^2 := by
  rw [penalty, max_eq_right hd]
  ring

theorem penaltyMono {b : ℝ} (hb : 0 ≤ b) (z : ℝ) : Monotone (penalty b z) := by
  intro x y h
  apply mul_le_mul_of_nonneg_left _ hb
  exact sub_le_sub (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
    (add_le_add h le_rfl)) 2) le_rfl

theorem tangent {b : ℝ} (hb : 0 ≤ b) (z m d : ℝ) :
    penalty b z m + 2*b*(max 0 (m+z))*(d-m) ≤ penalty b z d := by
  let y := max 0 (m+z)
  have hy : 0 ≤ y := le_max_left _ _
  have hy2 : y * (m+z) = y^2 := by
    unfold y
    rcases le_total 0 (m+z) with h|h
    · rw [max_eq_right h, sq]
    · rw [max_eq_left h]; ring
  have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (d+z)) hy
  have h2 := sq_nonneg (max 0 (d+z) - y)
  unfold penalty
  change b*(y^2-z^2) + 2*b*y*(d-m) ≤ _
  rw [show 2*b*y*(d-m) = b*(2*y*(d-m)) by ring, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hb
  nlinarith

theorem columnBound {ι : Type*} [Fintype ι] (d : ι → ℝ) (m b z g price : ℝ)
    (hb : 0 ≤ b) (mean : (∑ i, d i) = Fintype.card ι * m)
    (envelope : price ≤ g + Fintype.card ι * penalty b z m) :
    price ≤ g + ∑ i, penalty b z (d i) := by
  have h := sum_le_sum (s := univ) fun i _ => tangent hb z m (d i)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mean, sub_self, mul_zero, add_zero] at h
  exact envelope.trans (by gcongr)

theorem regroup {J B : Type*} [Fintype J] [Fintype B] (r g : J → ℝ) (h : J → B → ℝ)
    (cut : B → ℝ) (hcol : ∀ j, r j ≤ g j + ∑ i, h j i)
    (hblock : ∀ i, ∑ j, h j i ≤ cut i) :
    ∑ j, r j ≤ (∑ j, g j) + ∑ i, cut i := by
  refine (sum_le_sum (s := univ) fun j _ => hcol j).trans ?_
  rw [sum_add_distrib, sum_comm (f := h)]
  exact add_le_add le_rfl (sum_le_sum fun i _ => hblock i)

theorem exhaustion {Ω : Type*} [Fintype Ω] (mass p : Ω → ℝ) (bad : Ω → Prop)
    [DecidablePred bad] (r : ℝ) (n : ℕ) (hn : 0 ≤ r)
    (hm : ∀ w, 0 ≤ mass w) (total : ∑ w, mass w ≤ 1)
    (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1)
    (good : ∀ w, ¬bad w → p w ≤ r) :
    ∑ w, mass w * p w ^ n ≤ (∑ w, if bad w then mass w else 0) + r^n := by
  have he : ∀ w, mass w * p w ^ n ≤ (if bad w then mass w else 0) + mass w * r^n := by
    intro w
    split
    next _ =>
      exact (mul_le_of_le_one_right (hm w) (pow_le_one₀ (hp w).1 (hp w).2)).trans
        (le_add_of_nonneg_right (mul_nonneg (hm w) (pow_nonneg hn _)))
    next h =>
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp w).1 (good w h) _) (hm w)
  refine (sum_le_sum (s := univ) fun w _ => he w).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (pow_nonneg hn _) total)

end AkitaExterior
