import Pool.RetryGate

namespace PooledCost.FixedMassPrices

open Independent EventPlanes JointRetry

variable {n : ℕ}

def test (w : Raw n) (p : ℚ) (v : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≤ 1) ∧ mean w v ≤ p

theorem hinge (w : Raw n) (x v : Fin n → ℚ) (p a b : ℚ)
    (hv : test w p v)
    (event : ∀ z : Fin n → ℚ, test w p z →
      mean w (fun i => z i * x i) ≤ mean w z * a + b) :
    mean w (fun i => v i * max (x i - a) 0) ≤ b := by
  let z := fun i => if a < x i then v i else 0
  have h : test w p z := by
    refine ⟨fun i => ?_, fun i => ?_, le_trans (average_le w (g := v) ?_) hv.2.2⟩
    · dsimp [z]
      split
      · exact hv.1 i
      · exact le_rfl
    · dsimp [z]
      split
      · exact hv.2.1 i
      · exact zero_le_one
    · intro i
      dsimp [z]
      split
      · exact le_rfl
      · exact hv.1 i
  have eq : (fun i => v i * max (x i - a) 0) =
      fun i => z i * x i + (-a) * z i := by
    funext i
    dsimp [z]
    split
    · rename_i hi
      rw [max_eq_left (by linarith only [hi])]
      ring
    · rename_i hi
      rw [max_eq_right (by linarith only [hi])]
      ring
  rw [eq, mean_add, mean_scale]
  linarith only [event z h]

theorem retry (w : Raw n) (q : Fin n → ℚ) (d : ℕ) (r p : ℚ)
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ 1)
    (hd : 0 < d) (hr : 0 ≤ r) (hp : 0 < p) (hpow : r ^ d ≤ p)
    (prices : ∀ v : Fin n → ℚ, test w p v → mean w v = p →
      mean w (fun i => v i * q i) < p * r) :
    mean w (weight q d) < p := by
  by_contra! h
  let z := weight q d
  have hz : 0 < mean w z := hp.trans_le h
  let t := p / mean w z
  have ht : 0 < t := div_pos hp hz
  have eq : t * mean w z = p := div_mul_cancel₀ p hz.ne'
  have ht' : t ≤ 1 := by
    have hc : t * mean w z ≤ 1 * mean w z := by rw [eq, one_mul]; exact h
    exact le_of_mul_le_mul_right hc hz
  let v := fun i => t * z i
  have hv : mean w v = p := by rw [show v = fun i => t * z i from rfl, mean_scale, eq]
  have good : test w p v := by
    refine ⟨fun i => mul_nonneg ht.le (pow_nonneg (hq i) d), ?_, hv.le⟩
    intro i
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (hq i) (hu i) (n := d)) ht.le).trans
      ((mul_one t).le.trans ht')
  have bound := prices v good hv
  have lo := mul_le_mul_of_nonneg_left
    (lower w q d hd r hq hr (hpow.trans h)) ht.le
  rw [show (fun i => v i * q i) = (fun i => t * (z i * q i)) from
      funext fun i => mul_assoc t (z i) (q i), mean_scale] at bound
  dsimp only [z] at eq bound
  rw [← mul_assoc, eq] at lo
  exact (not_lt.mpr lo) bound

end PooledCost.FixedMassPrices
