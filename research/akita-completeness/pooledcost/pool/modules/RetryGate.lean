import Pool.CommonGate
import Pool.EventPlanes

namespace PooledCost.JointRetry

open Independent EventPlanes

variable {n k m : ℕ}

theorem tangent (q r : ℚ) (hq : 0 ≤ q) (hr : 0 ≤ r) (d : ℕ) :
    (d + 1 : ℚ) * r * q ^ d ≤ d * q ^ (d + 1) + r ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_left ih hr
    have h' := mul_nonneg
      (mul_nonneg (by positivity : (0 : ℚ) ≤ d + 1) (sq_nonneg (q-r))) (pow_nonneg hq d)
    push_cast
    simp only [pow_succ] at h ⊢
    nlinarith only [h,h']

def weight (q : Fin n → ℚ) (d : ℕ) (i : Fin n) : ℚ := q i ^ d

theorem lower (w : Raw n) (q : Fin n → ℚ) (d : ℕ) (hd : 0 < d) (r : ℚ)
    (hq : ∀ i, 0 ≤ q i) (hr : 0 ≤ r) (hp : r ^ d ≤ mean w (weight q d)) :
    mean w (weight q d) * r ≤ mean w (fun i => weight q d i * q i) := by
  have h := average_le w fun i => tangent (q i) r (hq i) hr d
  simp only [mean_scale, mean_add, mean_const, pow_succ] at h
  have h' := mul_le_mul_of_nonneg_right hp hr
  have hn : (0 : ℚ) < d := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ hn
  unfold weight at *
  linarith only [h, h']

theorem survival (w : Raw n) (q : Fin n → ℚ) (d : ℕ) (hd : 0 < d) (r : ℚ)
    (b : Fin k → Fin n → ℚ) (t c : Fin k → ℚ)
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ 1) (hr : 0 ≤ r)
    (hp : r ^ d ≤ mean w (weight q d))
    (pos : 0 < mean w (weight q d)) (price : ∀ i, q i ≤ ∑ j, b j i)
    (calls : ∀ j, mean w (fun i => max (b j i - t j) 0) ≤
      mean w (weight q d) * (c j - t j)) :
    r ≤ ∑ j, c j := by
  have lo : ∀ i, 0 ≤ weight q d i := fun i => pow_nonneg (hq i) _
  have hi : ∀ i, weight q d i ≤ 1 := fun i => pow_le_one₀ (hq i) (hu i)
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ mean w (fun i => weight q d i * q i) := lower w q d hd r hq hr hp
    _ ≤ mean w (fun i => weight q d i * ∑ j, b j i) :=
      average_le w fun i => mul_le_mul_of_nonneg_left (price i) (lo i)
    _ = ∑ j, mean w (fun i => weight q d i * b j i) := by
      simp only [mean, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hgate := LocalPrice.gate_piece w (weight q d) (b j) (t j) lo hi
      linarith only [hgate, calls j]


theorem exclusion (w : Raw n) (q : Fin n → ℚ) (d : ℕ) (hd : 0 < d)
    (b : Fin k → Fin n → ℚ) (u : ℚ)
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ 1)
    (price : ∀ i, q i ≤ ∑ j, b j i) (hu0 : 0 ≤ u)
    (bands : ∀ p : ℚ, u < p → p ≤ 1 →
      ∃ (r : ℚ) (t c : Fin k → ℚ), 0 ≤ r ∧ r ^ d ≤ p ∧
        (∀ j, mean w (fun i => max (b j i - t j) 0) ≤ p * (c j - t j)) ∧
        ∑ j, c j < r) :
    mean w (weight q d) ≤ u := by
  by_contra! larger
  have h : mean w (weight q d) ≤ 1 := by
    exact (average_le w (g := fun _ => 1) fun i => pow_le_one₀ (hq i) (hu i)).trans
      (mean_const w 1).le
  obtain ⟨r,t,c,hr,hp,hc,hlt⟩ := bands _ larger h
  exact hlt.not_ge
    (survival w q d hd r b t c hq hu hr hp (hu0.trans_lt larger) price hc)

theorem integrate (w : Raw m) (v : Fin m → Raw n) (q : Fin m → Fin n → ℚ)
    (d : ℕ) (hd : 0 < d) (b : Fin m → Fin k → Fin n → ℚ)
    (floor slope : ℚ) (fee : Fin m → ℚ) (bad : Fin m → Bool)
    (hq : ∀ a i, 0 ≤ q a i) (hu : ∀ a i, q a i ≤ 1)
    (price : ∀ a i, q a i ≤ ∑ j, b a j i)
    (hf : 0 ≤ floor) (hs : 0 ≤ slope) (hfee : ∀ a, 0 ≤ fee a)
    (budget : mean w fee ≤ 1)
    (bands : ∀ a, bad a = false → ∀ p : ℚ, floor + slope * fee a < p → p ≤ 1 →
      ∃ (r : ℚ) (t c : Fin k → ℚ), 0 ≤ r ∧ r ^ d ≤ p ∧
        (∀ j, mean (v a) (fun i => max (b a j i - t j) 0) ≤ p * (c j - t j)) ∧
        ∑ j, c j < r) :
    mean w (fun a => mean (v a) (weight (q a) d)) ≤
      floor + slope + Mask.tail w bad := by
  have h : ∀ a, mean (v a) (weight (q a) d) ≤
      (floor + slope * fee a) + (if bad a then 1 else 0) := by
    intro a
    have hn := add_nonneg hf (mul_nonneg hs (hfee a))
    cases hbad : bad a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact exclusion _ _ _ hd _ _ (hq a) (hu a) (price a) hn (bands a hbad)
    | true =>
      have h' := (average_le (v a) (f := weight (q a) d) (g := fun _ => 1)
        fun i => pow_le_one₀ (hq a i) (hu a i)).trans (mean_const (v a) 1).le
      simp only [↓reduceIte]
      exact le_add_of_nonneg_of_le hn h'
  have h' := average_le w h
  rw [mean_add, mean_add, mean_const, mean_scale] at h'
  exact h'.trans (add_le_add (add_le_add le_rfl
    (mul_le_of_le_one_right hs budget)) le_rfl)

end PooledCost.JointRetry
