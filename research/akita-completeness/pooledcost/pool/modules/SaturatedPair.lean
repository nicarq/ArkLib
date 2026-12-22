import Pool.EventPlanes
import Mathlib.Tactic.NormNum

namespace PooledCost.SaturatedPair

open Finset Independent EventPlanes

variable {n : ℕ}

def stop (h : Prefix n) (i : Fin n) : ℚ := if h.pass i then 0 else 1

theorem pooledLine (h : Prefix n) (i : Fin n) (m : Fin 512 → ℚ)
    (enabled : allowance h ≤ cutoff * scale)
    (price : ∀ j, -63567263 + 10841 * m j ≤ min (10^9) (h.C i j : ℚ)) :
    -32546438656 + 10841 * (∑ j, m j) + (-scale) * stop h i + (-allowance h)
      ≤ proposal h i := by
  have e : -32546438656 + 10841 * (∑ j, m j) ≤ min scale (bill h i) := by
    have u := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      le_trans (price j) (min_le_left _ _)
    have v := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      le_trans (price j) (min_le_right _ _)
    rw [sum_add_distrib, ← mul_sum] at u v
    apply le_min
    · norm_num [scale] at u ⊢
      exact u
    · norm_num [bill] at v ⊢
      exact v
  have a : 0 ≤ allowance h := by
    unfold allowance V
    exact mul_nonneg (by norm_num [alpha]) (sum_nonneg fun j _ => by positivity)
  by_cases pass : h.pass i = true
  · simp only [stop, proposal, pass, enabled, and_self, ite_true, mul_zero, add_zero]
    refine le_min ?_ (le_trans ?_ (le_max_left _ _))
    · linarith only [le_trans e (min_le_left _ _)]
    · linarith only [le_trans e (min_le_right _ _)]
  · simp [stop, proposal, pass]
    linarith only [a, le_trans e (min_le_left _ _)]

theorem witness (h : Prefix n) (m : Fin n → Fin 512 → ℚ)
    (floorV : V h = 7726610880)
    (xd : alpha * (7726610880 - 509958579976) / gap ≤ h.xD)
    (upper : h.xD ≤ 4 / 5)
    (price : ∀ i j, -63567263 + 10841 * m i j ≤ min (10^9) (h.C i j : ℚ))
    (cost : 512 * (931179431 / 100000) ≤ mean h.raw (fun i => ∑ j, m i j)) :
    28707110 / 10^9 - 1015 / 1000 * mean h.raw (stop h) ≤ response h := by
  have enabled : allowance h ≤ cutoff * scale := by
    norm_num [allowance, floorV, cutoff, gap, scale, alpha]
  have u := average_le h.raw fun i => pooledLine h i (m i) enabled (price i)
  rw [mean_add, mean_const, mean_add, mean_scale, mean_add, mean_const, mean_scale] at u
  have a : 0 ≤ mean h.raw (stop h) := by
    unfold mean
    exact sum_nonneg fun i _ => mul_nonneg (h.raw.nonneg i) (by unfold stop; split <;> norm_num)
  have r : gap / (scale - alpha * 7726610880) ≤ multiplier h.xD := by
    have l : ¬ 99 / 100 ≤ h.xD := by linarith only [upper]
    rw [multiplier, ite_eq_right l, ite_eq_left upper]
    apply (div_le_div_iff₀ (by norm_num [scale, alpha]) (by linarith only [upper])).mpr
    norm_num [gap, scale, alpha] at xd ⊢
    linarith only [xd]
  have w := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left r (by norm_num [gamma, gap, scale, alpha] : 0 ≤ gamma / gap))
    (le_max_right (mean h.raw (proposal h) - credit h) 0)
  unfold response
  refine le_trans ?_ w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_max_left (mean h.raw (proposal h) - credit h) 0)
    (by norm_num [scale, alpha, gamma, gap]))
  norm_num [credit, floorV, scale, beta, allowance, alpha, gamma, gap] at u ⊢
  linarith only [u,a,cost]

end PooledCost.SaturatedPair
