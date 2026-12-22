import Pool.RowMoment

namespace PooledCost.WeightedDeletion

variable {I A : Type} [Fintype I] [Nonempty I] [Fintype A]

theorem exponents (z b : ℝ) (p q D E B : ℕ)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hb : 0 ≤ b)
    (hq : q ≠ 0) (slope : z ^ p ≤ b ^ q)
    (distance : D * q + p * E ≤ B * q) :
    z ^ B ≤ z ^ D * b ^ E := by
  apply (pow_le_pow_iff_left₀ (pow_nonneg hz B)
    (mul_nonneg (pow_nonneg hz D) (pow_nonneg hb E)) hq).mp
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm E q]
  have h := pow_le_pow_of_le_one hz hz' distance
  rw [pow_add, pow_mul z p] at h
  refine h.trans ?_
  rw [pow_mul b]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hz _) slope E)
    (by positivity)

theorem interpolate (w : A → ℝ) (z b C : ℝ) (p q k : ℕ) (d : I → A → ℕ) (e : I → ℕ)
    (hw : ∀ a, 0 ≤ w a) (hz : 0 ≤ z) (hz' : z ≤ 1) (hb : 0 ≤ b)
    (hq : q ≠ 0) (slope : z ^ p ≤ b ^ q)
    (distance : ∀ a, (∑ i, d i a) * q + p * ∑ i, e i ≤ k * Fintype.card I * q)
    (moment : ∀ i, ∑ a, w a * (z ^ d i a * b ^ e i) ≤ C) :
    (∑ a, w a) * z ^ k ≤ C := by
  let n := Fintype.card I
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have count : ∑ _i : I, (1 : ℝ) = n := by simp [n]
  have point (a : A) : z ^ k * n ≤ ∑ i, z ^ d i a * b ^ e i := by
    have h := exponents z b p q _ _ _ hz hz' hb hq slope (distance a)
    rw [pow_mul, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib] at h
    have am := Real.geom_mean_le_arith_mean Finset.univ (fun _i : I => (1 : ℝ))
      (fun i => z ^ d i a * b ^ e i) (by simp) (count.symm ▸ hn') (by intros; positivity)
    simp only [count, Real.rpow_one, one_mul] at am
    have low := Real.rpow_le_rpow (by positivity) h (inv_nonneg.mpr hn'.le)
    rw [Real.pow_rpow_inv_natCast (pow_nonneg hz _) hn] at low
    exact (le_div_iff₀ hn').mp (low.trans am)
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ = ∑ a, w a * (z ^ k * n) := by rw [mul_assoc, Finset.sum_mul]
    _ ≤ ∑ a, w a * ∑ i, z ^ d i a * b ^ e i :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (point a) (hw a)
    _ = ∑ i, ∑ a, w a * (z ^ d i a * b ^ e i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _i : I, C := Finset.sum_le_sum fun i _ => moment i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem box (w : A → ℝ) (C : ℝ) (d : I → A → ℕ) (e : I → ℕ)
    (hw : ∀ a, 0 ≤ w a)
    (distance : ∀ a, (∑ i, d i a) * 30 + 11 * ∑ i, e i ≤ 734 * Fintype.card I * 30)
    (moment : ∀ i, ∑ a, w a * ((7/100) ^ d i a * (19/50) ^ e i) ≤ C) :
    (∑ a, w a) * (7/100) ^ 734 ≤ C :=
  interpolate w (7/100) (19/50) C 11 30 734 d e hw
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) distance moment

theorem extract (n d e r : ℚ) (active : 4*734 ≤ d + 11/30*e)
    (lost : 101/10*e ≤ 65/1000*r) (deleted : r ≤ 18*(3322+1024*20))
    (weighted : n ≤ d+e) :
    12255 + (132/86)*n ≤ 101/10*d := by
  linarith only [active, lost, deleted, weighted]

theorem anchor (a b : ℕ) (first : a ≤ 75) (second : b ≤ 670) :
    42 * a + 43 * b ≤ 43 * 42 * 18 := by
  omega

end PooledCost.WeightedDeletion
