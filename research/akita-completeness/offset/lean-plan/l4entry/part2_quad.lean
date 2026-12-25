/-! ## Step 5b of Lemma 5.4: the variance of a quadratic form in independent centered entries

For independent centered `ξ_j` with variance `s` and fourth moment at most `3 s²`, and a symmetric
`G`, `Var(ξᵀ G ξ) ≤ 2 s² ‖G‖_F²` and `E ξᵀ G ξ = s · tr G`. -/

namespace Chain

namespace FinProb

section QuadForm

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

/-- The diagonal part of the centered quadratic form. -/
def qfA (ξ : D → ℝ) (s : ℝ) (G : ι → ι → ℝ) (x : ι → D) : ℝ :=
  ∑ j, G j j * (ξ (x j) ^ 2 - s)

/-- The off-diagonal part of the quadratic form. -/
def qfB (ξ : D → ℝ) (G : ι → ι → ℝ) (x : ι → D) : ℝ :=
  ∑ p : ι × ι, if p.1 = p.2 then 0 else G p.1 p.2 * (ξ (x p.1) * ξ (x p.2))

omit [Fintype D] in
theorem qf_split (ξ : D → ℝ) (s : ℝ) (G : ι → ι → ℝ) (x : ι → D) :
    ∑ j, ∑ k, G j k * (ξ (x j) * ξ (x k)) - s * ∑ j, G j j = qfA ξ s G x + qfB ξ G x := by
  unfold qfA qfB
  rw [Fintype.sum_prod_type, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : ∀ k, G j k * (ξ (x j) * ξ (x k))
      = (if j = k then G j k * (ξ (x j) * ξ (x k)) else 0)
        + (if j = k then 0 else G j k * (ξ (x j) * ξ (x k))) := by
    intro k
    split_ifs <;> simp
  rw [sum_congr rfl fun k _ => h k, sum_add_distrib, sum_ite_eq univ j]
  simp only [mem_univ, ↓reduceIte]
  ring

variable (Q : ι → FinProb D) (ξ : D → ℝ) {s : ℝ}

theorem E_qfA (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s) (G : ι → ι → ℝ) :
    (pi Q).E (qfA ξ s G) = 0 := by
  show (pi Q).E (fun x => ∑ j, G j j * (ξ (x j) ^ 2 - s)) = 0
  rw [E_sum]
  refine sum_eq_zero fun j _ => ?_
  refine (E_pi_eval Q j (fun d => G j j * (ξ d ^ 2 - s))).trans ?_
  rw [E_const_mul, E_sub, hm2, E_const, sub_self, mul_zero]

theorem E_qfA_sq (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (hm4 : ∀ i, (Q i).E (fun d => ξ d ^ 4) ≤ 3 * s ^ 2) (G : ι → ι → ℝ) :
    (pi Q).E (fun x => qfA ξ s G x ^ 2) ≤ 2 * s ^ 2 * ∑ j, G j j ^ 2 := by
  show (pi Q).E (fun x => (∑ j, G j j * (ξ (x j) ^ 2 - s)) ^ 2) ≤ _
  rw [E_sq_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hc : (Q j).E (fun d => G j j * (ξ d ^ 2 - s)) = 0 := by
    rw [E_const_mul, E_sub, hm2, E_const, sub_self, mul_zero]
  refine (sum_eq_single j (fun l _ hl => ?_) (fun h => absurd (mem_univ j) h)).trans_le ?_
  · exact (E_pi_two Q (Ne.symm hl) (fun d => G j j * (ξ d ^ 2 - s))
      (fun d => G l l * (ξ d ^ 2 - s))).trans (by rw [hc, zero_mul])
  · refine (E_pi_eval Q j
      (fun d => G j j * (ξ d ^ 2 - s) * (G j j * (ξ d ^ 2 - s)))).trans_le ?_
    have h2 : (fun d => G j j * (ξ d ^ 2 - s) * (G j j * (ξ d ^ 2 - s)))
        = fun d => G j j ^ 2 * (ξ d ^ 4 + (-(2 * s) * ξ d ^ 2 + s ^ 2)) := by
      funext d
      ring
    rw [h2, E_const_mul, E_add, E_add, E_const_mul, hm2, E_const]
    nlinarith [mul_nonneg (sq_nonneg (G j j)) (sub_nonneg.2 (hm4 j))]

theorem E_four_zero (hm1 : ∀ i, (Q i).E ξ = 0) {j k l m : ι} (hk : k ≠ j) (hl : l ≠ j)
    (hm : m ≠ j) (c : ℝ) :
    (pi Q).E (fun x => c * (ξ (x j) * ξ (x k) * (ξ (x l) * ξ (x m)))) = 0 := by
  have h := E_pi_centered Q j ξ (hm1 j) (fun x => c * (ξ (x k) * (ξ (x l) * ξ (x m))))
    (by
      intro x d
      simp only [Function.update_of_ne hk, Function.update_of_ne hl, Function.update_of_ne hm])
  rw [← h]
  congr 1
  funext x
  ring

theorem E_qfB (hm1 : ∀ i, (Q i).E ξ = 0) (G : ι → ι → ℝ) : (pi Q).E (qfB ξ G) = 0 := by
  show (pi Q).E (fun x => ∑ p : ι × ι,
    if p.1 = p.2 then 0 else G p.1 p.2 * (ξ (x p.1) * ξ (x p.2))) = 0
  rw [E_sum]
  refine sum_eq_zero fun p _ => ?_
  obtain ⟨j, k⟩ := p
  dsimp only
  by_cases hjk : j = k
  · simp [hjk, E_const]
  · simp only [hjk, ↓reduceIte]
    have h := E_pi_two Q hjk (fun d => G j k * ξ d) ξ
    rw [hm1 k, mul_zero] at h
    rw [← h]
    congr 1
    funext x
    ring

theorem E_qfB_sq (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (G : ι → ι → ℝ) :
    (pi Q).E (fun x => qfB ξ G x ^ 2)
      = ∑ p : ι × ι, if p.1 = p.2 then 0
          else s ^ 2 * (G p.1 p.2 ^ 2 + G p.1 p.2 * G p.2 p.1) := by
  show (pi Q).E (fun x => (∑ p : ι × ι,
    if p.1 = p.2 then 0 else G p.1 p.2 * (ξ (x p.1) * ξ (x p.2))) ^ 2) = _
  rw [E_sq_sum]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨j, k⟩ := p
  dsimp only
  by_cases hjk : j = k
  · simp [hjk, E_const]
  · simp only [hjk, ↓reduceIte]
    have hne : ((j, k) : ι × ι) ≠ (k, j) := fun h => hjk (Prod.ext_iff.1 h).1
    have hsq : ∀ c c' : ℝ, (pi Q).E (fun x => c * (ξ (x j) * ξ (x k)) * (c' * (ξ (x k) * ξ (x j))))
        = c * c' * s ^ 2 := by
      intro c c'
      have h := E_pi_two Q hjk (fun d => c * ξ d ^ 2) (fun d => c' * ξ d ^ 2)
      rw [E_const_mul, E_const_mul, hm2, hm2] at h
      rw [show c * c' * s ^ 2 = c * s * (c' * s) by ring, ← h]
      congr 1
      funext x
      ring
    rw [sum_eq_add (j, k) (k, j) hne ?_ (fun h => absurd (mem_univ _) h)
      (fun h => absurd (mem_univ _) h)]
    · dsimp only
      simp only [hjk, Ne.symm hjk, ↓reduceIte]
      have h1 : (pi Q).E (fun x => G j k * (ξ (x j) * ξ (x k)) * (G j k * (ξ (x j) * ξ (x k))))
          = G j k * G j k * s ^ 2 := by
        rw [← hsq (G j k) (G j k)]
        congr 1
        funext x
        ring
      rw [h1, hsq]
      ring
    · rintro ⟨l, m⟩ - ⟨h1, h2⟩
      dsimp only
      by_cases hlm : l = m
      · simp [hlm, E_const]
      · simp only [hlm, ↓reduceIte]
        by_cases hj : l ≠ j ∧ m ≠ j
        · have h := E_four_zero Q ξ hm1 (Ne.symm hjk) hj.1 hj.2 (G j k * G l m)
          rw [← h]
          congr 1
          funext x
          ring
        · by_cases hk : l ≠ k ∧ m ≠ k
          · have h := E_four_zero Q ξ hm1 hjk hk.1 hk.2 (G j k * G l m)
            rw [← h]
            congr 1
            funext x
            ring
          · exfalso
            have h1' : ¬ (l = j ∧ m = k) := fun h => h1 (Prod.ext h.1 h.2)
            have h2' : ¬ (l = k ∧ m = j) := fun h => h2 (Prod.ext h.1 h.2)
            by_cases a1 : l = j <;> by_cases a2 : m = j <;> by_cases a3 : l = k <;>
              by_cases a4 : m = k <;> simp_all

theorem E_qfA_mul_qfB (hm1 : ∀ i, (Q i).E ξ = 0) (G : ι → ι → ℝ) :
    (pi Q).E (fun x => qfA ξ s G x * qfB ξ G x) = 0 := by
  show (pi Q).E (fun x => (∑ j, G j j * (ξ (x j) ^ 2 - s)) * ∑ p : ι × ι,
    if p.1 = p.2 then 0 else G p.1 p.2 * (ξ (x p.1) * ξ (x p.2))) = 0
  rw [E_mul_sum]
  refine sum_eq_zero fun j _ => sum_eq_zero fun p _ => ?_
  obtain ⟨l, m⟩ := p
  dsimp only
  by_cases hlm : l = m
  · simp [hlm, E_const]
  · simp only [hlm, ↓reduceIte]
    by_cases hl : l = j
    · have hmj : m ≠ j := fun h => hlm (hl.trans h.symm)
      have h := E_pi_centered Q m ξ (hm1 m)
        (fun x => G j j * (ξ (x j) ^ 2 - s) * G l m * ξ (x l))
        (by
          intro x d
          simp only [Function.update_of_ne (Ne.symm hmj), Function.update_of_ne hlm])
      rw [← h]
      congr 1
      funext x
      ring
    · have h := E_pi_centered Q l ξ (hm1 l)
        (fun x => G j j * (ξ (x j) ^ 2 - s) * G l m * ξ (x m))
        (by
          intro x d
          simp only [Function.update_of_ne (Ne.symm hl), Function.update_of_ne (Ne.symm hlm)])
      rw [← h]
      congr 1
      funext x
      ring

/-- The mean of the quadratic form is `s · tr G`. -/
theorem E_quadForm (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (G : ι → ι → ℝ) :
    (pi Q).E (fun x => ∑ j, ∑ k, G j k * (ξ (x j) * ξ (x k)) - s * ∑ j, G j j) = 0 := by
  simp only [qf_split]
  rw [E_add, E_qfA Q ξ hm2, E_qfB Q ξ hm1, add_zero]

/-- **Variance of a quadratic form** (completeness-v2.md Lemma 5.4 Step 5b, first bound). -/
theorem E_quadForm_sq (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (hm4 : ∀ i, (Q i).E (fun d => ξ d ^ 4) ≤ 3 * s ^ 2) (G : ι → ι → ℝ)
    (hG : ∀ j k, G j k = G k j) :
    (pi Q).E (fun x => (∑ j, ∑ k, G j k * (ξ (x j) * ξ (x k)) - s * ∑ j, G j j) ^ 2)
      ≤ 2 * s ^ 2 * ∑ j, ∑ k, G j k ^ 2 := by
  simp only [qf_split]
  have h : (fun x => (qfA ξ s G x + qfB ξ G x) ^ 2)
      = fun x => qfA ξ s G x ^ 2 + (2 * (qfA ξ s G x * qfB ξ G x) + qfB ξ G x ^ 2) := by
    funext x
    ring
  rw [h, E_add, E_add, E_const_mul, E_qfA_mul_qfB Q ξ hm1, E_qfB_sq Q ξ hm1 hm2]
  have hA := E_qfA_sq Q ξ hm2 hm4 G
  have hB : (∑ p : ι × ι, if p.1 = p.2 then 0
        else s ^ 2 * (G p.1 p.2 ^ 2 + G p.1 p.2 * G p.2 p.1))
      = 2 * s ^ 2 * ∑ j, ∑ k, (if j = k then 0 else G j k ^ 2) := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    dsimp only
    split_ifs
    · simp
    · rw [hG k j]
      ring
  have hD : ∑ j, ∑ k, G j k ^ 2
      = ∑ j, G j j ^ 2 + ∑ j, ∑ k, (if j = k then 0 else G j k ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h : ∀ k, G j k ^ 2
        = (if j = k then G j k ^ 2 else 0) + (if j = k then 0 else G j k ^ 2) := by
      intro k
      split_ifs <;> simp
    rw [sum_congr rfl fun k _ => h k, sum_add_distrib, sum_ite_eq univ j]
    simp only [mem_univ, ↓reduceIte]
  rw [hB, hD]
  linarith

end QuadForm

end FinProb

end Chain

