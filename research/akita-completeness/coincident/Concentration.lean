import Mathlib

open Finset

namespace DigitActivation

theorem geometricStep {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℝ) (pos : ∀ i, 0 ≤ g i) :
    ∏ i, g i ≤ (∑ i, g i ^ Fintype.card ι) / (Fintype.card ι : ℝ) := by
  have n := Fintype.card_ne_zero (α := ι)
  have nz : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast n
  have c : (∑ _i : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ nz]
  have h := Real.geom_mean_le_arith_mean_weighted univ
    (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (fun i => g i ^ Fintype.card ι)
    (fun _ _ => by positivity) c (fun i _ => pow_nonneg (pos i) _)
  simp only [fun i => Real.pow_rpow_inv_natCast (pos i) n, ← mul_sum] at h
  rw [div_eq_inv_mul]
  exact h

theorem productMoment {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (f : ι → α → ℝ) (c : ℝ) (pos : ∀ i x, 0 ≤ f i x)
    (each : ∀ i, ∑ x, (f i x)^Fintype.card ι ≤ c) :
    ∑ x, ∏ i, f i x ≤ c := by
  have nz : (0 : ℝ) < Fintype.card ι := by positivity
  calc
    _ ≤ ∑ x, (∑ i, (f i x)^Fintype.card ι) / (Fintype.card ι : ℝ) :=
        sum_le_sum fun x _ => geometricStep _ fun i => pos i x
    _ ≤ c := by
      rw [← sum_div, sum_comm, div_le_iff₀ nz]
      simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm] using
        (sum_le_sum (s := univ) fun i _ => each i)

theorem characterBound {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (f : ι → α → ℂ) (w : α → ℂ) (c : ℝ) (hw : ∀ x, ‖w x‖ = 1)
    (each : ∀ i, ∑ x, ‖f i x‖^Fintype.card ι ≤ c) :
    ‖∑ x, w x * ∏ i, f i x‖ ≤ c := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, hw, one_mul, norm_prod]
  exact productMoment (fun i x => ‖f i x‖) c (fun _ _ => norm_nonneg _) each

theorem signCount (a : Fin 64 → ℕ) (n : ℕ) (total : ∑ i, a i = 41*n) :
    41*n-3*64 ≤ ∑ i, (a i-3) := by
  have h := sum_le_sum (s := univ) (fun i _ => show a i ≤ (a i-3)+3 by omega)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, total] at h
  omega

theorem fourPerChain (z : Fin 5 → ℤ) (s : ℤ) (hs : 0 < s)
    (step : ∀ i : Fin 4, z i.castSucc + 2*s ≤ z i.succ) :
    ¬ (∀ i, -4*s ≤ z i ∧ z i ≤ 3*s) := by
  intro box
  have a : z 0 + 2*s ≤ z 1 := step 0
  have b : z 1 + 2*s ≤ z 2 := step 1
  have c : z 2 + 2*s ≤ z 3 := step 2
  have d : z 3 + 2*s ≤ z 4 := step 3
  linarith [(box 0).1, (box 4).2]

def allowance (t : ℕ → ℕ) (d : ℕ) := ∑ i ∈ range d, t (i+1)

theorem prefixStep (t : ℕ → ℕ) (mono : Antitone t) {s d : ℕ} (le : s ≤ d) :
    allowance t s + t d * (d-s) ≤ allowance t d := by
  unfold allowance
  rw [← sum_range_add_sum_Ico _ le]
  refine Nat.add_le_add_left ?_ _
  have a := sum_le_sum (s := Ico s d) fun i hi =>
    mono (show i+1 ≤ d from (mem_Ico.mp hi).2)
  simpa only [sum_const, Nat.card_Ico, smul_eq_mul, Nat.mul_comm] using a

theorem capacity {α : Type*} (rank : Finset α → ℕ) (n : ℕ) (t : ℕ → ℕ)
    (mono : Antitone t)
    (rows : ∀ E, E.card ≤ n*rank E)
    (deficit : ∀ E, t (rank E) < n → ∃ F : Finset α, F ⊆ E ∧ rank F < rank E ∧
      E.card ≤ F.card + t (rank E)*(rank E-rank F))
    (E : Finset α) : E.card ≤ allowance t (rank E) := by
  generalize hd : rank E = d
  induction d using Nat.strong_induction_on generalizing E with
  | ind d ih =>
    by_cases small : t d < n
    · obtain ⟨F, _, hF, bound⟩ := deficit E (hd.symm ▸ small)
      rw [hd] at hF bound
      exact (bound.trans (Nat.add_le_add_right (ih _ hF F rfl) _)).trans (prefixStep t mono hF.le)
    · have z := prefixStep t mono (Nat.zero_le d)
      simp [allowance] at z
      have b := rows E
      rw [hd] at b
      exact (b.trans (Nat.mul_le_mul_right _ (le_of_not_gt small))).trans z

theorem directions715 :
    6*715+652+388+260+188+144+116+96+82+72+64+56+52+48+44+42+38+36+
      2*34+32+2*30+2*28+3*26+3*24+5*22+7*20+12*18+22*16+59*14+783*12+1124*10 =
        29314 ∧ 29314 < 41*715 := by decide

end DigitActivation
