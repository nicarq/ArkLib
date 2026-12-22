import Pool.RowMoment
import Mathlib.Data.Fintype.BigOperators

namespace PooledCost.BoundedReads

variable {I A J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
  [Fintype A]

def average (p : J → A → ℝ) (j : J) (f : (J → A) → ℝ) (x : J → A) : ℝ :=
  ∑ a, p j a * f (Function.update x j a)

def integrate (p : J → A → ℝ) : List J → ((J → A) → ℝ) → (J → A) → ℝ
  | [], f => f
  | j :: js, f => integrate p js (average p j f)

theorem monotone (p : J → A → ℝ) (hp : ∀ j a, 0 < p j a) (js : List J)
    (f g : (J → A) → ℝ) (h : ∀ x, f x ≤ g x) (x : J → A) :
    integrate p js f x ≤ integrate p js g x := by
  induction js generalizing f g with
  | nil => exact h x
  | cons j js ih =>
    rw [integrate, integrate]
    refine ih _ _ (fun y => Finset.sum_le_sum fun a _ => ?_)
    exact mul_le_mul_of_nonneg_left (h _) (hp j a).le

theorem coordinate (w : A → ℝ) (p : ∀ a, 0 < w a) (total : ∑ a, w a = 1)
    (s : Finset I) (n : ℕ) (hn : n ≠ 0) (hs : s.card = n)
    (f : I → A → ℝ) (v : I → ℝ) (hf : ∀ i a, 0 < f i a) (hv : ∀ i, 0 < v i)
    (moment : ∀ i, (∑ a, w a * f i a ^ n) = v i ^ n)
    (unused : ∀ i, i ∉ s → ∀ a b, f i a = f i b) :
    (∑ a, w a * ∏ i, f i a) ≤ ∏ i, v i := by
  have count : Fintype.card s = n := (Fintype.card_coe s).trans hs
  have : Nonempty s := Fintype.card_pos_iff.mp (count.symm ▸ Nat.pos_of_ne_zero hn)
  have bound : (∑ a, w a * ∏ i ∈ s, f i a) ≤ ∏ i ∈ s, v i := by
    simp_rw [Finset.prod_subtype s (fun _ => Iff.rfl)]
    exact RowMoment.holder w (fun i : s => f i) (fun i : s => v i)
      (fun a => (p a).le) (fun i a => (hf i a).le) (fun i => hv i)
      (fun i => by rw [count]; exact (moment i).le)
  have other (a : A) : (∏ i ∈ sᶜ, f i a) = ∏ i ∈ sᶜ, v i := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have h := moment i
    simp_rw [fun b => unused i (Finset.mem_compl.mp hi) b a] at h
    rw [← Finset.sum_mul, total, one_mul] at h
    rw [← Real.pow_rpow_inv_natCast (hf i a).le hn, h, Real.pow_rpow_inv_natCast (hv i).le hn]
  simp_rw [← Finset.prod_mul_prod_compl s, other, ← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right bound (Finset.prod_nonneg (fun i _ => (hv i).le))

theorem holder [Nonempty A] (p : J → A → ℝ) (hp : ∀ j a, 0 < p j a)
    (total : ∀ j, ∑ a, p j a = 1) (js : List J) (x : J → A)
    (s : J → Finset I) (n : ℕ) (hn : n ≠ 0) (counts : ∀ j, (s j).card = n)
    (f : I → (J → A) → ℝ) (hf : ∀ i y, 0 < f i y)
    (unused : ∀ j i, i ∉ s j → ∀ y a, f i (Function.update y j a) = f i y) :
    integrate p js (fun y => ∏ i, f i y) x ≤
      ∏ i, (integrate p js (fun y => f i y ^ n) x) ^ ((n : ℝ)⁻¹) := by
  induction js generalizing f with
  | nil =>
    simp only [integrate, Real.pow_rpow_inv_natCast (hf _ _).le hn, le_refl]
  | cons j js ih =>
    let g (i : I) (y : J → A) := (average p j (fun z => f i z ^ n) y) ^ ((n : ℝ)⁻¹)
    have pos (i : I) (y : J → A) : 0 < average p j (fun z => f i z ^ n) y :=
      Finset.sum_pos (fun a _ => mul_pos (hp j a) (pow_pos (hf i _) n)) Finset.univ_nonempty
    have hg (i : I) (y : J → A) : 0 < g i y := Real.rpow_pos_of_pos (pos i y) _
    have ident (i : I) (y : J → A) :
        g i y ^ n = average p j (fun z => f i z ^ n) y :=
      Real.rpow_inv_natCast_pow (pos i y).le hn
    have support (k : J) (i : I) (hi : i ∉ s k) (y : J → A) (a : A) :
        g i (Function.update y k a) = g i y := by
      by_cases h : k = j
      · subst k
        simp only [g, average, Function.update_idem]
      · simp only [g, average, Function.update_comm h, unused k i hi]
    have one (y : J → A) : average p j (fun z => ∏ i, f i z) y ≤ ∏ i, g i y := by
      refine coordinate (p j) (hp j) (total j) (s j) n hn (counts j)
        (fun i a => f i (Function.update y j a)) (fun i => g i y)
        (fun i _ => hf i _) (fun i => hg i y) (fun i => (ident i y).symm) ?_
      exact fun i hi a b => (unused j i hi y a).trans (unused j i hi y b).symm
    have h := ih g hg support
    simp_rw [ident] at h
    simp only [integrate]
    exact (monotone p hp js _ _ one x).trans h

end PooledCost.BoundedReads
