import Pool.EventPlanes
import Pool.EightLane

namespace PooledCost.MissingEnergy

open Finset Independent EventPlanes

variable {n m : ℕ}

theorem endpoint (p x l c : ℚ) (f : ℚ → ℚ)
    (hc : 0 < c) (hp : 0 ≤ p) (hpc : p ≤ c)
    (convex : c * f (x + p) ≤ (c - p) * f x + p * f (x + c)) :
    f (x + p) ≤ l * p + max (f x) (f (x + c) - l * c) := by
  have h := mul_le_mul_of_nonneg_left
    (le_max_left (f x) (f (x+c)-l*c)) (sub_nonneg.mpr hpc)
  have k := mul_le_mul_of_nonneg_left
    (le_max_right (f x) (f (x+c)-l*c)) hp
  apply le_of_mul_le_mul_left _ hc
  linarith only [h,k,convex]

theorem priced (w : Raw n) (x b f : Fin n → ℚ) (a : ℚ → ℚ) (l c u : ℚ)
    (hc : 0 < c) (hl : 0 ≤ l) (hu : mean w b ≤ u)
    (bounds : ∀ i, 0 ≤ b i ∧ b i ≤ c)
    (convex : ∀ i, c * a (x i + b i) ≤ (c - b i) * a (x i) + b i * a (x i + c))
    (majorant : ∀ i, a (x i) ≤ f i ∧ a (x i + c) - l * c ≤ f i) :
    mean w (fun i => a (x i + b i)) ≤ l * u + mean w f := by
  have h : mean w (fun i => a (x i + b i)) ≤ mean w (fun i => l * b i + f i) :=
    average_le w fun i => le_trans
      (endpoint (b i) (x i) l c a hc (bounds i).1 (bounds i).2 (convex i))
      (add_le_add le_rfl (max_le (majorant i).1 (majorant i).2))
  rw [mean_add,mean_scale] at h
  exact le_trans h (add_le_add (mul_le_mul_of_nonneg_left hu hl) le_rfl)

theorem lane (w : Raw n) (pay hit count : Fin n → ℚ)
    (h : ∀ i, 1608 * hit i + 551 * count i ≤ pay i)
    (ph : 765 / 1000 ≤ mean w hit) (pc : 3 ≤ mean w count) :
    2879 ≤ mean w pay := by
  have h' := average_le w h
  rw [mean_add,mean_scale,mean_scale] at h'
  linarith only [ph,pc,h']

theorem group (w : Raw n) (cost : Fin 16 → Fin n → ℚ)
    (pay : Fin 4 → Fin n → ℚ)
    (bound : ∀ i, ∑ j, pay j i ≤ 4 * (16 * 14336 - ∑ k, cost k i))
    (lanes : ∀ j, 16 * 2879 ≤ mean w (pay j)) :
    mean w (fun i => ∑ k, cost k i) ≤ 183312 := by
  have h : mean w (fun i => ∑ j, pay j i) ≤
      mean w (fun i => 4 * (16 * 14336) + (-4) * ∑ k, cost k i) := by
    apply average_le
    intro i
    linarith only [bound i]
  rw [mean_add,mean_const,mean_scale] at h
  have e : mean w (fun i => ∑ j, pay j i) = ∑ j, mean w (pay j) := by
    simp only [mean, Finset.mul_sum]
    rw [sum_comm]
  have q : ∑ _ : Fin 4, (16 * 2879 : ℚ) ≤ ∑ j, mean w (pay j) :=
    sum_le_sum fun j _ => lanes j
  norm_num at q
  linarith only [e,q,h]

end PooledCost.MissingEnergy
