import Pool.PrefixPhase
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

namespace PooledCost.OpenCenter

open Finset

variable {I U : Type}

theorem centering (s : Finset I) (h f : I → ℂ) (t : ℝ)
    (ht : 0 ≤ t) (small : t ≤ 1)
    (unit : ∀ i ∈ s, ‖h i‖ ≤ 1) (cap : ∀ i ∈ s, ‖f i‖ ≤ t) :
    ‖(∏ i ∈ s, h i) - ∏ i ∈ s, (h i - f i)‖ ≤
      s.card * t + 3 ^ s.card * t ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sq_nonneg]
  | @insert i s hi ih =>
    have prev := ih (fun j hj => unit j (mem_insert_of_mem hj))
      (fun j hj => cap j (mem_insert_of_mem hj))
    have hu := unit i (mem_insert_self _ _)
    have hf := cap i (mem_insert_self _ _)
    have scale : ‖h i - f i‖ ≤ 1 + t := (norm_sub_le _ _).trans (add_le_add hu hf)
    have one : ‖∏ j ∈ s, h j‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j hj => unit j (mem_insert_of_mem hj))
    have n : (s.card : ℝ) ≤ 3 ^ s.card := by
      suffices ∀ m : ℕ, (m : ℝ) ≤ 3 ^ m by exact this _
      intro m
      induction m with
      | zero => simp
      | succ m h =>
        rw [Nat.cast_succ, pow_succ]
        have e : (1:ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
        linarith only [h,e]
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_succ, pow_succ]
    let a := ∏ j ∈ s, h j
    let b := ∏ j ∈ s, (h j - f j)
    rw [show h i * a - (h i - f i) * b = f i * a + (h i - f i) * (a - b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul hf one (norm_nonneg _) ht)
      (mul_le_mul scale prev (norm_nonneg _) (by linarith only [ht]))).trans ?_
    have left := mul_le_mul_of_nonneg_right n (sq_nonneg t)
    have right := mul_le_mul_of_nonneg_right small
      (mul_nonneg (show (0:ℝ) ≤ 3 ^ s.card by positivity) (sq_nonneg t))
    linarith only [left,right]

variable [Fintype U]

theorem integrated (w : U → ℝ) (t : U → ℝ) (p : U → Finset I)
    (h f : U → I → ℂ) (n : ℕ) (d : ℝ)
    (nonneg : ∀ u, 0 ≤ w u) (total : ∑ u, w u = 1)
    (ht : ∀ u, 0 ≤ t u) (small : ∀ u, t u ≤ 1)
    (count : ∀ u, (p u).card ≤ n)
    (unit : ∀ u, ∀ i ∈ p u, ‖h u i‖ ≤ 1)
    (cap : ∀ u, ∀ i ∈ p u, ‖f u i‖ ≤ t u)
    (positive : 0 ≤ d) (second : ∑ u, w u * t u ^ 2 ≤ d ^ 2) :
    (∑ u, w u * ‖(∏ i ∈ p u, h u i) - ∏ i ∈ p u, (h u i - f u i)‖) ≤
      n * d + 3 ^ n * d ^ 2 := by
  have first : ∑ u, w u * t u ≤ d :=
    le_of_sq_le_sq ((PrefixPhase.real_average w t nonneg total).trans second) positive
  calc
    _ ≤ ∑ u, w u * (n * t u + 3 ^ n * t u ^ 2) := by
      refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (nonneg u)
      refine (centering (p u) (h u) (f u) (t u) (ht u) (small u) (unit u) (cap u)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast count u) (ht u))
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (count u)) (sq_nonneg _))
    _ = n * (∑ u, w u * t u) + 3 ^ n * (∑ u, w u * t u ^ 2) := by
      simp only [mul_add, sum_add_distrib, mul_sum, mul_left_comm (w _)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left first (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left second (by positivity))

end PooledCost.OpenCenter
