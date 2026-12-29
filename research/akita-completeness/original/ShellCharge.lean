import ShellArcs
import ShellMoments

open Finset AkitaFilter
open scoped Classical

namespace AkitaOriginal.Stock.Incidence
noncomputable section

def pairWeight (x y : ℂ) : ℝ :=
  min (radialWeight ‖x‖) (radialWeight ‖y‖) / ‖x-y‖

theorem radial_nonneg (x : ℝ) : 0 ≤ radialWeight x := by
  unfold radialWeight
  positivity

theorem pair_nonneg (x y : ℂ) : 0 ≤ pairWeight x y :=
  div_nonneg (le_min (radial_nonneg _) (radial_nonneg _)) (norm_nonneg _)

def edge (x w : ℂ) : ℝ := if InRing (w+x) then 1 else 0

private theorem row_inequality (d t z : ℝ) (ht : 0 < t) (hd : d = 0 ∨ 1 ≤ d)
    (_hz : 0 ≤ z) (hz' : 0 < d → 8.99 ≤ z) :
    2 * d ≤ 2 / 8.99 ^ 4 * (z ^ 2) ^ 2 + t / (6 * 27 ^ 3) * (z ^ 2) ^ 3 +
      1 / t * (d * (d - 1) * (6 * 27 ^ 3 / z ^ 6)) := by
  rcases hd with h | h
  · rw [h, mul_zero, zero_mul, zero_mul, mul_zero, add_zero]
    positivity
  have hw := hz' (by linarith)
  have hp : 0 < z := by linarith
  have h1 : 2 ≤ 2 / 8.99 ^ 4 * (z ^ 2) ^ 2 := by
    rw [← pow_mul]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8.99) hw 4]
  let a := t / (6 * 27 ^ 3) * (z ^ 2) ^ 3
  have ha : 0 < a := by unfold a; positivity
  have hb : 2 * d - 2 ≤ a + d * (d - 1) / a := by
    rw [← sub_le_iff_le_add', le_div_iff₀ ha]
    nlinarith [sq_nonneg (a - (d - 1))]
  have he : d * (d - 1) / a = 1 / t * (d * (d - 1) * (6 * 27 ^ 3 / z ^ 6)) := by
    unfold a
    field_simp
  rw [he] at hb
  unfold a at hb
  linarith

private theorem row_charge {ι : Type} (X : Finset ι) (x : ι → ℂ) (w : ℂ) (t : ℝ)
    (ht : 0 < t) (hx : ∀ i ∈ X, ‖x i‖ ≤ 4) :
    2 * (∑ i ∈ X, edge (x i) w) ≤
    2 / 8.99 ^ 4 * (‖w‖ ^ 2) ^ 2 + t / (6 * 27 ^ 3) * (‖w‖ ^ 2) ^ 3 +
    1 / t * ∑ i ∈ X, ∑ j ∈ X.erase i,
      (if InBoth (x i) (x j) w then kernelWeight w else 0) := by
  let D := X.filter fun i => InRing (w + x i)
  have hcard : ∑ i ∈ X, edge (x i) w = (D.card : ℝ) := by
    simp [edge, D]
  have hpair : (∑ i ∈ X, ∑ j ∈ X.erase i,
      (if InBoth (x i) (x j) w then kernelWeight w else 0)) =
      (D.card : ℝ) * (D.card - 1 : ℝ) * kernelWeight w := by
    have he (i : ι) (hX : i ∈ X) : ∑ j ∈ X.erase i,
        (if InBoth (x i) (x j) w then kernelWeight w else 0) =
        if InRing (w + x i) then (D.card - 1 : ℝ) * kernelWeight w else 0 := by
      by_cases hi : InRing (w + x i)
      · have hd : i ∈ D := mem_filter.mpr ⟨hX, hi⟩
        have hs : ((X.erase i).filter fun j => InBoth (x i) (x j) w) = D.erase i := by
          ext j
          simp [InBoth, D, hi, and_assoc]
        rw [← sum_filter, hs, ite_eq_left hi, sum_const, nsmul_eq_mul, card_erase_of_mem hd,
          Nat.cast_sub (card_pos.mpr ⟨_,hd⟩), Nat.cast_one]
      · simp [InBoth, hi]
    rw [sum_congr rfl he, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  rw [hcard, hpair]
  apply row_inequality _ _ _ ht (by exact_mod_cast (show D.card = 0 ∨ 1 ≤ D.card by omega))
    (norm_nonneg _)
  intro hd
  obtain ⟨i, hi⟩ := card_pos.mp (by exact_mod_cast hd : 0 < D.card)
  have hs := (mem_filter.mp hi).2.1
  unfold innerRadius at hs
  linarith [norm_add_le w (x i), hx i (mem_filter.mp hi).1]

def pairBudget {ι : Type} (A : Finset ι) (x : ι → ℂ) (L : ℕ) (δ : ℝ) (i : ι) :=
  (L : ℝ) * radialWeight ‖x i‖ + sliceRate δ * ∑ j ∈ A, pairWeight (x i) (x j)

theorem exposure_charge {ι : Type} {X A : Finset ι} {x : ι → ℂ}
    {Y : Finset (Fin 32 → ℤ)} {w : (Fin 32 → ℤ) → ℂ} {y e L : ℕ} {δ t : ℝ}
    (ht : 0 < t) (hX : X ⊆ A) (hL : X.card = L)
    (hx : ∀ i ∈ A, ‖x i‖ ≤ 4)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0.000007 ≤ ‖x i - x j‖)
    (he : Even e) (he2 : 2 < e) (hy : 2 * y < e) (hp : 0.000000000002 < δ)
    (hδ : δ ^ 2 * (16 * (e - 2 : ℝ) / 15) ^ 15 ≤ 1)
    (hs : ∀ a ∈ Y, IsShell y a)
    (hi : ∀ a ∈ Y, ∀ b ∈ Y, ‖eval a (oddRoot 32 0) - eval b (oddRoot 32 0)‖ = ‖w a - w b‖) :
    2 * (∑ a ∈ Y, ∑ i ∈ X, edge (x i) (w a)) ≤
      2 / 8.99 ^ 4 * (∑ a ∈ Y, (‖w a‖ ^ 2) ^ 2) +
      t / (6 * 27 ^ 3) * (∑ a ∈ Y, (‖w a‖ ^ 2) ^ 3) +
      1 / t * (((e / (e - 2*y) : ℕ) : ℝ) * ∑ i ∈ X, pairBudget A x L δ i) := by
  rw [mul_sum]
  refine (sum_le_sum fun a (_ : a ∈ Y) => row_charge X x (w a) t ht
    (fun i h => hx i (hX h))).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i hii => ?_
  rw [sum_comm]
  have hr : 0 ≤ sliceRate δ := by
    unfold sliceRate
    exact div_nonneg (by norm_num) (by linarith)
  have step (j : ι) (hj : j ∈ X.erase i) :
      ∑ a ∈ Y, (if InBoth (x i) (x j) (w a) then kernelWeight (w a) else 0) ≤
        ((e / (e - 2*y) : ℕ) : ℝ) *
        (radialWeight ‖x i‖ + sliceRate δ * pairWeight (x i) (x j)) := by
    obtain ⟨hji,hjj⟩ := mem_erase.mp hj
    rw [← sum_filter]
    refine (pair_charge (hx _ (hX hii)) (hx _ (hX hjj))
      (hd _ (hX hii) _ (hX hjj) (Ne.symm hji)) he he2 hy hp hδ w
      (fun a h => hs a (mem_filter.mp h).1)
      (fun a ha b hb => hi a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
      (fun _ h => (mem_filter.mp h).2)).trans ?_
    rw [mul_comm (_ + _) _, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul, one_mul, pairWeight, div_mul_eq_mul_div, mul_div_assoc]
    exact add_le_add (min_le_left _ _) le_rfl
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold pairBudget
  have hsize : #(X.erase i) ≤ L := hL ▸ card_le_card (erase_subset _ _)
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (radial_nonneg _))
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      ((erase_subset i X).trans hX) fun _ _ _ => pair_nonneg _ _) hr)

end
end AkitaOriginal.Stock.Incidence
