import Pool.Sorting
import Pool.ExpectedHinge

namespace FourWord.Hinge

variable {k : ℕ} {Ω : Type*} [Fintype Ω]

theorem iid_bound (p : Ω → ℚ) (R : ℕ → Ω → ℚ)
    (hp : ∀ w, 0 ≤ p w) (hR : ∀ w, Monotone fun n => R n w) (t : ℚ) (x : Fin k → ℕ) :
    (k : ℚ) * iid p R t x ≤ ∑ i, iid p R t (fun _ : Fin k => x i) :=
  Sorting.diagonal_bound (iid p R t) (iid_symmetric p R t) (iid_supermodular p R hp hR t) x

theorem scaled_mean (v : Fin k → ℚ) (t : ℚ) :
    (k : ℚ) * max ((∑ i, v i) / k - t) 0 = max (∑ i, (v i - t)) 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg k), mul_sub, mul_zero,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem iid_sum (p : Ω → ℚ) (R : ℕ → Ω → ℚ) (t : ℚ) (x : Fin k → ℕ) :
    (k : ℚ) * iid p R t x =
      ∑ w : Fin k → Ω, (∏ i, p (w i)) * max (∑ i, (R (x i) (w i) - t)) 0 := by
  rw [iid_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_left_comm, scaled_mean (fun i => R (x i) (w i))]

theorem comparison (p : Ω → ℚ) (R : ℕ → Ω → ℚ) (upper : ℕ → ℚ) (t ρ ε : ℚ)
    (hp : ∀ w, 0 ≤ p w) (hR : ∀ w, Monotone fun n => R n w)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (x : Fin k → ℕ) :
    ρ * (∑ w : Fin k → Ω, (∏ i, p (w i)) * max (∑ i, (R (x i) (w i) - t)) 0) +
      ε * max (∑ i, (upper (x i) - t)) 0 ≤
      ∑ i, (ρ * iid p R t (fun _ : Fin k => x i) + ε * max (upper (x i) - t) 0) := by
  rw [← iid_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (iid_bound p R hp hR t x) hρ)
    (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hε)
  · exact Finset.sum_le_sum fun i _ => le_max_left _ _
  · exact Finset.sum_nonneg fun i _ => le_max_right _ _

theorem comparison_mean (p : Ω → ℚ) (R : ℕ → Ω → ℚ) (upper : ℕ → ℚ) (t ρ ε : ℚ)
    (hp : ∀ w, 0 ≤ p w) (hR : ∀ w, Monotone fun n => R n w)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (x : Fin k → ℕ) :
    (k : ℚ) * (ρ * iid p R t x + ε * max ((∑ i, upper (x i)) / k - t) 0) ≤
      ∑ i, (ρ * iid p R t (fun _ : Fin k => x i) + ε * max (upper (x i) - t) 0) := by
  rw [mul_add, mul_left_comm (k : ℚ) ρ, mul_left_comm (k : ℚ) ε,
    iid_sum, scaled_mean (fun i => upper (x i))]
  exact comparison p R upper t ρ ε hp hR hρ hε x

end FourWord.Hinge
