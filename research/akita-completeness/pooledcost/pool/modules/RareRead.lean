import Pool.NativeWindows

namespace PooledCost.RareRead

variable {Ω P V : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [DecidableEq V]

theorem predictable (w x y : Ω → ℚ) (past : Ω → P) (value : Ω → V)
    (alive : P → ℚ) (predict : P → V) (d : ℚ)
    (mass : ∀ a, 0 ≤ w a) (pos : ∀ p, 0 ≤ alive p)
    (known : ∀ a, x a = alive (past a))
    (forces : ∀ a, y a ≤ if value a = predict (past a) then x a else 0)
    (atom : ∀ p v,
      (∑ a, if past a = p ∧ value a = v then w a else 0)
        ≤ d * ∑ a, if past a = p then w a else 0) :
    ∑ a, w a * y a ≤ d * ∑ a, w a * x a := by
  have h (a : Ω) :
      w a * y a ≤ ∑ p, alive p *
        (if past a = p ∧ value a = predict p then w a else 0) := by
    rw [Finset.sum_eq_single (past a)]
    · specialize forces a
      rw [known a] at forces
      by_cases he : value a = predict (past a)
      · simp only [he, and_self, ↓reduceIte] at forces ⊢
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left forces (mass a)
      · simp only [he, and_false, ↓reduceIte, mul_zero] at forces ⊢
        exact mul_nonpos_of_nonneg_of_nonpos (mass a) forces
    · intro p _ hp
      simp [Ne.symm hp]
    · simp
  have back (a : Ω) :
      (∑ p, alive p * (if past a = p then w a else 0)) = w a * x a := by
    simp [known, mul_comm]
  calc
    _ ≤ ∑ a, ∑ p, alive p * (if past a = p ∧ value a = predict p then w a else 0) :=
      Finset.sum_le_sum fun a _ => h a
    _ = ∑ p, alive p * ∑ a, if past a = p ∧ value a = predict p then w a else 0 := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ p, alive p * (d * ∑ a, if past a = p then w a else 0) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (atom p (predict p)) (pos p)
    _ = _ := by
      simp_rw [mul_left_comm (alive _) d, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => back a

theorem sequence (w : Ω → ℚ) (x : ℕ → Ω → ℚ) (d : ℚ) (n : ℕ) (pos : 0 ≤ d)
    (initial : ∑ a, w a * x 0 a ≤ 1)
    (step : ∀ i < n, ∑ a, w a * x (i+1) a ≤ d * ∑ a, w a * x i a) :
    ∑ a, w a * x n a ≤ d^n := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    rw [pow_succ']
    exact (step n n.lt_succ_self).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi => step i (Nat.lt_succ_of_lt hi)) pos)

end PooledCost.RareRead
