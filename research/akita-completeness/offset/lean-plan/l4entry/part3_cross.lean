/-! ## Step 5c of Lemma 5.4: the cross term

`T = Σ_j ξ_j a_j`, where the coefficient `a_j` of a coordinate in column `e` may read the
coordinates of column `e'` only if `Rd e e'`, and never those of its own column. Then
`E T = 0` and `E T² ≤ n · s · E Σ_j a_j²`, with `n` a bound on the number of columns `e'` that
read `e` and are read by it, `e` included. -/

namespace Chain

namespace FinProb

section CrossTerm

variable {ι D Ec : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype Ec] [DecidableEq Ec]

theorem E_cross (Q : ι → FinProb D) (ξ : D → ℝ) (hm1 : ∀ i, (Q i).E ξ = 0)
    (a : (ι → D) → ι → ℝ) (hself : ∀ j x d, a (Function.update x j d) j = a x j) :
    (pi Q).E (fun x => ∑ j, ξ (x j) * a x j) = 0 := by
  rw [E_sum]
  exact sum_eq_zero fun j _ => E_pi_centered Q j ξ (hm1 j) (fun x => a x j) (hself j)

theorem E_cross_sq (Q : ι → FinProb D) (ξ : D → ℝ) {s : ℝ} (hm1 : ∀ i, (Q i).E ξ = 0)
    (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s) (col : ι → Ec) (Rd : Ec → Ec → Prop)
    (hirr : ∀ e, ¬ Rd e e) (a : (ι → D) → ι → ℝ)
    (hdep : ∀ j l, ¬ Rd (col j) (col l) → ∀ x d, a (Function.update x l d) j = a x j)
    {n : ℕ} (hn : ∀ e, #(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ≤ n) :
    (pi Q).E (fun x => (∑ j, ξ (x j) * a x j) ^ 2)
      ≤ n * (s * (pi Q).E fun x => ∑ j, a x j ^ 2) := by
  set T : Ec → (ι → D) → ℝ := fun e x => ∑ j, if col j = e then ξ (x j) * a x j else 0 with hT
  have hsum : ∀ x, ∑ j, ξ (x j) * a x j = ∑ e, T e x := by
    intro x
    simp only [hT]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_eq univ (col j)]
    simp
  have hterm0 : ∀ j l, j ≠ l → (¬ Rd (col j) (col l) ∨ ¬ Rd (col l) (col j)) →
      (pi Q).E (fun x => ξ (x j) * a x j * (ξ (x l) * a x l)) = 0 := by
    intro j l hjl h
    rcases h with h | h
    · have h0 := E_pi_centered Q l ξ (hm1 l) (fun x => ξ (x j) * a x j * a x l)
        (by
          intro x d
          simp only [Function.update_of_ne hjl, hdep j l h, hdep l l (hirr _)])
      rw [← h0]
      congr 1
      funext x
      ring
    · have h0 := E_pi_centered Q j ξ (hm1 j) (fun x => a x j * (ξ (x l) * a x l))
        (by
          intro x d
          simp only [Function.update_of_ne (Ne.symm hjl), hdep j j (hirr _), hdep l j h])
      rw [← h0]
      congr 1
      funext x
      ring
  have hTT0 : ∀ e e', e' ≠ e → ¬ (Rd e e' ∧ Rd e' e) →
      (pi Q).E (fun x => T e x * T e' x) = 0 := by
    intro e e' hne hR
    simp only [hT]
    rw [E_mul_sum]
    refine sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_
    by_cases hj : col j = e
    · by_cases hl : col l = e'
      · simp only [hj, hl, ite_true]
        refine hterm0 j l (fun h => hne (by rw [← hl, ← hj, h])) ?_
        rw [hj, hl]
        exact not_and_or.1 hR
      · simp [hl, E_const]
    · simp [hj, E_const]
  have hTsq : ∀ e, (pi Q).E (fun x => T e x ^ 2)
      = ∑ j, if col j = e then s * (pi Q).E (fun x => a x j ^ 2) else 0 := by
    intro e
    simp only [hT]
    rw [E_sq_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : col j = e
    · simp only [hj, ite_true]
      refine (sum_eq_single j (fun l _ hl => ?_) (fun h => absurd (mem_univ j) h)).trans ?_
      · by_cases hl' : col l = e
        · simp only [hl', ite_true]
          exact hterm0 j l (Ne.symm hl) (Or.inl (by rw [hj, hl']; exact hirr e))
        · simp [hl', E_const]
      · simp only [hj, ite_true]
        have h0 := E_pi_factor Q j (fun d => ξ d ^ 2) (fun x => a x j ^ 2)
          (by
            intro x d
            simp only [hdep j j (hirr _)])
        rw [hm2] at h0
        rw [← h0]
        congr 1
        funext x
        ring
    · simp [hj, E_const]
  have hc0 : ∀ e, 0 ≤ (pi Q).E (fun x => T e x ^ 2) := fun e =>
    E_nonneg _ fun _ => sq_nonneg _
  have hpair : ∀ e e', (pi Q).E (fun x => T e x * T e' x)
      ≤ if (e' = e ∨ (Rd e e' ∧ Rd e' e))
        then ((pi Q).E (fun x => T e x ^ 2) + (pi Q).E (fun x => T e' x ^ 2)) / 2 else 0 := by
    intro e e'
    split_ifs with h
    · have h1 : (pi Q).E (fun x => T e x * T e' x)
          ≤ (pi Q).E (fun x => 1 / 2 * (T e x ^ 2 + T e' x ^ 2)) :=
        E_mono _ fun x => by nlinarith [sq_nonneg (T e x - T e' x)]
      rw [E_const_mul, E_add] at h1
      linarith
    · exact (hTT0 e e' (not_or.1 h).1 (not_or.1 h).2).le
  obtain ⟨c, hc⟩ : ∃ c : Ec → ℝ, c = fun e => (pi Q).E (fun x => T e x ^ 2) := ⟨_, rfl⟩
  have hcT : ∀ e, (pi Q).E (fun x => T e x ^ 2) = c e := fun e => by rw [hc]
  simp only [hcT] at hpair hc0 hTsq
  have hPsymm : ∀ e e', (e' = e ∨ (Rd e e' ∧ Rd e' e)) ↔ (e = e' ∨ (Rd e' e ∧ Rd e e')) :=
    fun e e' => ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
      fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  have hfun : (fun x => (∑ j, ξ (x j) * a x j) ^ 2) = fun x => (∑ e, T e x) ^ 2 :=
    funext fun x => by rw [hsum x]
  rw [hfun, E_sq_sum]
  calc ∑ e, ∑ e', (pi Q).E (fun x => T e x * T e' x)
      ≤ ∑ e, ∑ e', (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then (c e + c e') / 2 else 0) :=
        sum_le_sum fun e _ => sum_le_sum fun e' _ => hpair e e'
    _ = ∑ e, ∑ e', (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then c e else 0) := by
        have h1 : ∑ e, ∑ e', (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then c e' else 0)
            = ∑ e, ∑ e', (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then c e else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_
          simp only [hPsymm e' e]
        have h2 : ∀ e e', (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then (c e + c e') / 2 else 0)
            = 1 / 2 * (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then c e else 0)
              + 1 / 2 * (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then c e' else 0) := by
          intro e e'
          split_ifs <;> ring
        simp only [h2, sum_add_distrib, ← mul_sum]
        rw [h1]
        ring
    _ = ∑ e, (#(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) : ℝ) * c e := by
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ e, (n : ℝ) * c e :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hn e) (hc0 e)
    _ = n * (s * (pi Q).E fun x => ∑ j, a x j ^ 2) := by
        rw [E_sum, ← mul_sum]
        congr 1
        simp only [hTsq]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_ite_eq univ (col j)]
        simp

end CrossTerm

end FinProb

end Chain

