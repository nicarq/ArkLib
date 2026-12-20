import Tariff

open Finset

namespace AkitaMajorization

variable {n : ℕ} {x y a : ℕ → ℝ}

theorem weighted_fourth
    (p : ∀ m ≤ n, ∑ i ∈ range m, x i ≤ ∑ i ∈ range m, y i)
    (ha : ∀ i < n, 0 ≤ a i) (hx : ∀ i < n, 0 ≤ x i)
    (da : AntitoneOn a (Set.Iio n)) (dx : AntitoneOn x (Set.Iio n)) :
    ∑ i ∈ range n, a i * x i ^ 4 ≤ ∑ i ∈ range n, a i * y i ^ 4 := by
  refine sum_support (fun i t => a i * t ^ 4) (fun i => a i * (4 * x i ^ 3))
    p ?_ ?_ ?_
  · intro i hi
    exact mul_nonneg (ha i hi) (mul_nonneg (by norm_num) (pow_nonneg (hx i hi) _))
  · intro i hi j hj hij
    exact mul_le_mul (da hi hj hij)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx j hj) (dx hi hj hij) 3) (by norm_num))
      (mul_nonneg (by norm_num) (pow_nonneg (hx j hj) _)) (ha i hi)
  · intro i hi
    linarith only [mul_le_mul_of_nonneg_left (fourth_support (x i) (y i)) (ha i hi)]

variable {K : Type*} [Fintype K] [Nonempty K] {k c : K → ℝ}
variable {M M' h h' : ℕ → ℝ}

theorem sum_tariff_fourth (hc : ∀ j, 0 ≤ c j)
    (pM : ∀ m ≤ n, ∑ i ∈ range m, M i ≤ ∑ i ∈ range m, M' i)
    (ph : ∀ m ≤ n, ∑ i ∈ range m, h i ≤ ∑ i ∈ range m, h' i)
    (dM : AntitoneOn M (Set.Iio n)) (dM' : AntitoneOn M' (Set.Iio n))
    (dh : AntitoneOn h (Set.Iio n))
    (hM : ∀ i < n, 0 ≤ M i) (hM' : ∀ i < n, 0 ≤ M' i)
    (lo : ∀ i < n, ∀ j, h i < k j) (hi : ∀ i < n, ∀ j, h' i < k j) :
    ∑ i ∈ range n, (M i * tariff k c (h i)) ^ 4 ≤
      ∑ i ∈ range n, (M' i * tariff k c (h' i)) ^ 4 := by
  have pos (i : ℕ) (hi' : i < n) := tariff_nonneg hc (lo i hi')
  have dt : AntitoneOn (fun i => tariff k c (h i)) (Set.Iio n) :=
    fun i hi' j hj hij => tariff_mono hc (lo j hj) (lo i hi') (dh hi' hj hij)
  have first := weighted_fourth (a := fun i => tariff k c (h i) ^ 4) pM
    (fun i hi' => pow_nonneg (pos i hi') _) hM
    (fun _ hi' j hj hij => pow_le_pow_left₀ (pos j hj) (dt hi' hj hij) _) dM
  have second := weighted_fourth (a := fun i => M' i ^ 4) (tariff_prefix hc ph dh lo hi)
    (fun i hi' => pow_nonneg (hM' i hi') _) pos
    (fun _ hi' j hj hij => pow_le_pow_left₀ (hM' j hj) (dM' hi' hj hij) _) dt
  simp only [mul_comm ((tariff k c _) ^ 4)] at first
  simpa only [mul_pow] using first.trans second

theorem charge_with_prices {price reserve : ℕ → ℝ}
    (p : ∀ m ≤ n, ∑ i ∈ range m, x i ≤ ∑ i ∈ range m, y i)
    (hp : ∀ i < n, 0 ≤ price i) (hr : ∀ i < n, 0 ≤ reserve i)
    (dp : AntitoneOn price (Set.Iio n)) (dr : AntitoneOn reserve (Set.Iio n)) :
    ∑ i ∈ range n, x i * (price i * reserve i) ≤
      ∑ i ∈ range n, y i * (price i * reserve i) := by
  refine sum_support (fun i z => z * (price i * reserve i))
    (fun i => price i * reserve i) p ?_ ?_ ?_
  · exact fun i hi => mul_nonneg (hp i hi) (hr i hi)
  · exact fun i hi j hj hij =>
      mul_le_mul (dp hi hj hij) (dr hi hj hij) (hr j hj) (hp i hi)
  · intro i _
    exact le_of_eq (by ring)

theorem pooled_credit {v w cost b : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (h : cost ≤ b * w * v) :
    max 0 (cost - b * w) ≤ b * w * max 0 (v - 1) := by
  apply max_le
  · exact mul_nonneg (mul_nonneg hb hw) (le_max_left _ _)
  · calc
      cost - b * w ≤ b * w * (v - 1) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hb hw)

end AkitaMajorization
