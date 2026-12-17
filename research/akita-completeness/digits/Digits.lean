import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import DigitMix

open Finset Real
namespace AkitaDigits

theorem carry (z : ℤ) :
    let x := (z + 8) % 16 - 8
    let y := ((z - x) / 16 + 8) % 16 - 8
    (-8 ≤ x ∧ x ≤ 7 ∧ -8 ≤ y ∧ y ≤ 7 ∧ (z - (x + 16 * y)) % 256 = 0) := by
  dsimp
  omega

theorem packPair (a b : ℝ) : (a+b)^2 + (b-a)^2 = 2*(a^2+b^2) := by ring

theorem logChord (x a b : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    (1-x)*log a + x*log b ≤ log ((1-x)*a+x*b) := by
  simpa only [smul_eq_mul] using
    strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb)
      (sub_nonneg.mpr hu) hx (by ring)

theorem expChord (x u : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    exp ((1+x)*u) ≤ (1-x)*exp u+x*exp (2*u) := by
  have h := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ (2*u))
    (sub_nonneg.mpr hu) hx (by ring)
  rw [show (1+x)*u = (1-x)*u+x*(2*u) by ring]
  simpa only [smul_eq_mul] using h

variable {ι : Type*} [Fintype ι]

theorem pairedGroups (f : ι → Fin 6 → ℝ) (w : ι → ℝ) (m : ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∑ i, w i * (f i 0 * f i 1 * f i 2)^2 ≤ m)
    (hb : ∑ i, w i * (f i 3 * f i 4 * f i 5)^2 ≤ m) :
    ∑ i, w i * ∏ j, f i j ≤ m := by
  apply le_trans _ (AkitaMixed.twoMasks (fun i => f i 0 * f i 1 * f i 2)
    (fun i => f i 3 * f i 4 * f i 5) w m hw ha hb)
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty]
  change w i * (f i 0 * (f i 1 * (f i 2 * (f i 3 * (f i 4 * (f i 5 * 1)))))) = _
  ring

theorem productTail (x : ι → ℝ) (a b : ℝ) (k : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ 1)
    (hk : k ≤ Fintype.card ι) (hs : (k:ℝ) ≤ ∑ i, x i) :
    a^(Fintype.card ι - k) * b^k ≤ ∏ i, ((1-x i)*a + x i*b) := by
  have hb := ha.trans_le hab
  have hp (i : ι) : 0 < (1-x i)*a + x i*b := by
    nlinarith [mul_nonneg (hx i) (sub_nonneg.mpr hab)]
  apply (log_le_log_iff (by positivity) (prod_pos fun i _ => hp i)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_prod (fun i _ => (hp i).ne'), Nat.cast_sub hk]
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => logChord (x i) a b (hx i) (hu i) ha hb))
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (log_le_log ha hab))]

theorem jointPrice [DecidableEq ι] (event : Finset ι) (p cost : ι → ℝ) (limit : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hc : ∀ i, 0 ≤ cost i) (he : ∀ i ∈ event, limit ≤ cost i) :
    (∑ i ∈ event, p i) * limit ≤ ∑ i, p i * cost i := by
  rw [sum_mul]
  apply le_trans (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hp i)))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ event)
    (fun i _ _ => mul_nonneg (hp i) (hc i))

theorem meanPrice (x : ι → ℝ) (hx : ∀ i, 0 < x i) (hp : 1 ≤ ∏ i, x i) :
    (Fintype.card ι : ℝ) ≤ ∑ i, x i := by
  have h := log_le_log zero_lt_one hp
  rw [log_one, log_prod (fun i _ => (hx i).ne')] at h
  have e := h.trans (sum_le_sum (s := univ) fun i _ => log_le_sub_one_of_pos (hx i))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at e
  exact sub_nonneg.mp e

theorem triangularRows {K : Type*} [Field K] {n : ℕ} {J : Type*}
    (row : Fin n → J → K) (pivot : Fin n → J)
    (diag : ∀ i, row i (pivot i) ≠ 0)
    (earlier : ∀ i j, i < j → row i (pivot j) = 0) :
    LinearIndependent K row := by
  rw [Fintype.linearIndependent_iff]
  intro a h i
  classical
  by_contra hi
  let s := univ.filter (fun j => a j ≠ 0)
  have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let t := s.max' hs
  have ht : a t ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  have eq := congrFun h (pivot t)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at eq
  rw [sum_eq_single t] at eq
  · exact mul_ne_zero ht (diag t) eq
  · intro j _ hj
    by_cases hz : a j = 0
    · simp [hz]
    have hlt := lt_of_le_of_ne (le_max' s j (mem_filter.mpr ⟨mem_univ _,hz⟩)) hj
    simp [earlier j t hlt]
  · simp

end AkitaDigits
