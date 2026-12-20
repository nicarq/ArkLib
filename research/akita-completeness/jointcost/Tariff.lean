import Majorization

open Finset

namespace AkitaMajorization

variable {K : Type*} [Fintype K] [Nonempty K]

noncomputable def tariff (k c : K → ℝ) (u : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun j => c j / (k j - u)

variable {k c : K → ℝ}

theorem tariff_nonneg (hc : ∀ j, 0 ≤ c j) {u : ℝ} (hu : ∀ j, u < k j) :
    0 ≤ tariff k c u := by
  obtain ⟨j⟩ := ‹Nonempty K›
  exact le_sup'_of_le (fun i => c i / (k i - u)) (mem_univ j)
    (div_nonneg (hc j) (sub_nonneg.mpr (hu j).le))

theorem tariff_mono (hc : ∀ j, 0 ≤ c j) :
    MonotoneOn (tariff k c) {u | ∀ j, u < k j} := by
  intro u _ v hv huv
  refine sup'_le _ _ fun j hj => le_sup'_of_le (fun i => c i / (k i - v)) hj ?_
  exact div_le_div₀ (hc j) le_rfl (sub_pos.mpr (hv j)) (sub_le_sub_left huv (k j))

theorem tariff_slopes (hc : ∀ j, 0 ≤ c j) :
    ∃ s : ℝ → ℝ, (∀ u, 0 ≤ s u) ∧ MonotoneOn s {u | ∀ j, u < k j} ∧
      ∀ u v, (∀ j, u < k j) → (∀ j, v < k j) →
        tariff k c u + (v - u) * s u ≤ tariff k c v := by
  have attained (u : ℝ) : ∃ j, tariff k c u = c j / (k j - u) := by
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty (fun i => c i / (k i - u))
    exact ⟨j, hj⟩
  choose pick hpick using attained
  let s (u : ℝ) := c (pick u) * ((k (pick u) - u)⁻¹) ^ 2
  have line (u v : ℝ) (hu : ∀ j, u < k j) (hv : ∀ j, v < k j) :
      tariff k c u + (v - u) * s u ≤ tariff k c v := by
    rw [hpick u]
    refine le_sup'_of_le (fun j => c j / (k j - v)) (mem_univ (pick u)) ?_
    have h := reciprocal_support (sub_pos.mpr (hu (pick u))) (sub_pos.mpr (hv (pick u)))
    rw [sub_sub_sub_cancel_left] at h
    simp only [s, div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left h (hc (pick u))]
  refine ⟨s, fun u => mul_nonneg (hc (pick u)) (sq_nonneg _), ?_, line⟩
  intro u hu v hv huv
  rcases huv.eq_or_lt with rfl | h
  · exact le_rfl
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    linarith only [line u v hu hv, line v u hv hu]

variable {n : ℕ} {M M' h h' : ℕ → ℝ}

theorem tariff_prefix (hc : ∀ j, 0 ≤ c j)
    (ph : ∀ m ≤ n, ∑ i ∈ range m, h i ≤ ∑ i ∈ range m, h' i)
    (dh : AntitoneOn h (Set.Iio n))
    (lo : ∀ i < n, ∀ j, h i < k j) (hi : ∀ i < n, ∀ j, h' i < k j) :
    ∀ m ≤ n, ∑ i ∈ range m, tariff k c (h i) ≤ ∑ i ∈ range m, tariff k c (h' i) := by
  obtain ⟨s, hs, ds, line⟩ := tariff_slopes (k := k) hc
  intro m hm
  refine sum_support (fun _ => tariff k c) (fun i => s (h i))
    (fun l hl => ph l (hl.trans hm)) (fun i _ => hs (h i)) ?_ ?_
  · intro i hi' j hj hij
    have hin := lt_of_lt_of_le hi' hm
    have hjn := lt_of_lt_of_le hj hm
    exact ds (lo j hjn) (lo i hin) (dh hin hjn hij)
  · intro i hi'
    exact line (h i) (h' i) (lo i (hi'.trans_le hm)) (hi i (hi'.trans_le hm))

theorem sum_tariff_excess (hc : ∀ j, 0 ≤ c j)
    (pM : ∀ m ≤ n, ∑ i ∈ range m, M i ≤ ∑ i ∈ range m, M' i)
    (ph : ∀ m ≤ n, ∑ i ∈ range m, h i ≤ ∑ i ∈ range m, h' i)
    (dM : AntitoneOn M (Set.Iio n)) (dM' : AntitoneOn M' (Set.Iio n))
    (dh : AntitoneOn h (Set.Iio n))
    (hM : ∀ i < n, 0 ≤ M i) (hM' : ∀ i < n, 0 ≤ M' i)
    (lo : ∀ i < n, ∀ j, h i < k j) (hi : ∀ i < n, ∀ j, h' i < k j) :
    ∑ i ∈ range n, max 0 ((M i * tariff k c (h i)) ^ 4 - 1) ≤
      ∑ i ∈ range n, max 0 ((M' i * tariff k c (h' i)) ^ 4 - 1) := by
  have pos (i : ℕ) (hi' : i < n) := tariff_nonneg hc (lo i hi')
  have dt : AntitoneOn (fun i => tariff k c (h i)) (Set.Iio n) :=
    fun i hi' j hj hij => tariff_mono hc (lo j hj) (lo i hi') (dh hi' hj hij)
  have first := sum_fourth_excess (a := fun i => tariff k c (h i) ^ 4) pM
    (fun i hi' => pow_nonneg (pos i hi') _) hM
    (fun _ hi' j hj hij => pow_le_pow_left₀ (pos j hj) (dt hi' hj hij) _) dM
  have second := sum_fourth_excess (a := fun i => M' i ^ 4) (tariff_prefix hc ph dh lo hi)
    (fun i hi' => pow_nonneg (hM' i hi') _) pos
    (fun _ hi' j hj hij => pow_le_pow_left₀ (hM' j hj) (dM' hi' hj hij) _) dt
  simp only [mul_comm ((tariff k c _) ^ 4)] at first
  simpa only [mul_pow] using first.trans second

end AkitaMajorization
