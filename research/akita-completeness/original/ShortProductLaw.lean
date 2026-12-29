import OrderLaw

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock.ShortProduct

variable {ι : Type*}

private def coeff (s : Finset ι) (w : ι → ℝ) (k : ℕ) :=
  ∑ A ∈ powersetCard k s, ∏ j ∈ A, w j

private theorem coeff_pos {s : Finset ι} {w : ι → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    {k : ℕ} (hk : k ≤ s.card) : 0 < coeff s w k := by
  exact sum_pos (fun A ha => prod_pos fun j hj => hw j ((mem_powersetCard.mp ha).1 hj))
    (powersetCard_nonempty.mpr hk)

private theorem coeff_nn {s : Finset ι} {w : ι → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    (k : ℕ) : 0 ≤ coeff s w k :=
  sum_nonneg fun _ ha => prod_nonneg fun j hj => (hw j ((mem_powersetCard.mp ha).1 hj)).le

private theorem coeff_insert {s : Finset ι} {a : ι} (ha : a ∉ s) (w : ι → ℝ) (k : ℕ) :
    coeff (insert a s) w (k+1) = coeff s w (k+1) + w a * coeff s w k := by
  have miss : ∀ {B : Finset ι} {r : ℕ}, B ∈ powersetCard r s → a ∉ B :=
    fun h hb => ha ((mem_powersetCard.mp h).1 hb)
  unfold coeff
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · exact congrArg (_ + ·) (sum_congr rfl fun B hb => prod_insert (miss hb))
  · intro B hb C hc he
    have hh := congrArg (fun D : Finset ι => D.erase a) he
    simpa only [erase_insert (miss hb), erase_insert (miss hc)] using hh
  · rw [disjoint_left]
    intro B hb h
    obtain ⟨C, _, rfl⟩ := mem_image.mp h
    exact miss hb (mem_insert_self _ _)

private theorem ratio {s : Finset ι} {w : ι → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    (k l : ℕ) (h : k ≤ l) :
    (↑l + 1 : ℝ) * coeff s w (l+1) * coeff s w k ≤
    (↑k + 1 : ℝ) * coeff s w (k+1) * coeff s w l := by
  induction s using Finset.induction_on generalizing k l with
  | empty => simp [coeff, powersetCard_eq_empty.mpr (show (∅ : Finset ι).card < l+1 by simp),
      powersetCard_eq_empty.mpr (show (∅ : Finset ι).card < k+1 by simp)]
  | @insert a s ha ih =>
    have hp := (hw a (mem_insert_self _ _)).le
    have hs : ∀ j ∈ s, 0 < w j := fun j hj => hw j (mem_insert_of_mem hj)
    have ih' := ih hs
    have base := ih' k l h
    rcases eq_or_lt_of_le h with he|hlt
    · subst l
      exact le_rfl
    cases l with
    | zero => omega
    | succ l =>
      have h₁ := ih' k l (by omega)
      rw [coeff_insert ha w k, coeff_insert ha w (l+1), coeff_insert ha w l]
      push_cast at base ⊢
      cases k with
      | zero =>
        have hz : coeff (insert a s) w 0 = coeff s w 0 := by simp [coeff]
        rw [hz]
        push_cast at base h₁ ⊢
        have extra : 0 ≤ w a ^ 2 * coeff s w 0 * coeff s w l := by
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (coeff_nn hs _)) (coeff_nn hs _)
        linarith only [base, mul_le_mul_of_nonneg_left h₁ hp, extra]
      | succ k =>
        have h₂ := ih' k (l+1) (by omega)
        have h₃ := ih' k l (by omega)
        rw [coeff_insert ha w k]
        push_cast at h₁ h₂ base ⊢
        have aux : coeff s w (l+1) * coeff s w k ≤ coeff s w (k+1) * coeff s w l := by
          have hkl : (k : ℝ) ≤ l := by exact_mod_cast (show k ≤ l by omega)
          apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) + 1 by positivity)
          linarith only [h₃, mul_le_mul_of_nonneg_right hkl (mul_nonneg (coeff_nn hs (l+1)) (coeff_nn hs k))]
        linarith only [base, mul_le_mul_of_nonneg_left h₁ hp,
          mul_le_mul_of_nonneg_left aux (sq_nonneg (w a)),
          mul_le_mul_of_nonneg_left h₂ hp, mul_le_mul_of_nonneg_left h₃ (sq_nonneg (w a))]

private theorem tail (e : ℕ → ℝ) (hn : ∀ j, 0 ≤ e j)
    (hr : ∀ j : ℕ, 12 ≤ j → ((j : ℝ) + 1) * e (j+1) ≤ 12 * e j) (n : ℕ) :
    ∑ k ∈ range n, e k ≤ ∑ k ∈ range 13, e k + 72 / 13 * e 12 := by
  have aux (j : ℕ) (hj : 15 ≤ j) :
      ∑ k ∈ range (j+1), e k + 3 * e j ≤ ∑ k ∈ range 13, e k + 72 / 13 * e 12 := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      have a := hr 12 le_rfl
      have b := hr 13 (by decide)
      have c := hr 14 (by decide)
      norm_num at a b c
      linarith only [a, b, c, hn 12]
    | succ j hj ih =>
      rw [sum_range_succ]
      have hj' : (15 : ℝ) ≤ j := by exact_mod_cast hj
      linarith only [ih, hr j (by omega), mul_le_mul_of_nonneg_right hj' (hn (j+1))]
  have h := aux (max n 15) (le_max_right _ _)
  have sub : range n ⊆ range (max n 15 + 1) := range_mono (by omega)
  exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hn i)).trans
    (le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hn _))) h)

private theorem front (e : ℕ → ℝ) (hn : ∀ j, 0 ≤ e j)
    (hr : ∀ j : ℕ, j ≤ 11 → 12 * e j ≤ ((j : ℝ) + 1) * e (j+1)) :
    ∑ k ∈ range 13, e k ≤ 121 / 12 * e 12 := by
  have h (j : ℕ) (hj : j ≤ 12) : e j ≤ e 12 := by
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      have hj' : (j : ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
      linarith only [hr j (by omega), mul_le_mul_of_nonneg_right hj' (hn (j+1)), ih]
  have h₁ : ∑ k ∈ range 7, e k ≤ ∑ _k ∈ range 7, (7 / 12 * e 12) := by
    apply sum_le_sum
    intro j hj
    have hj' : (j : ℝ) ≤ 6 := by exact_mod_cast (show j ≤ 6 from Nat.le_of_lt_succ (mem_range.mp hj))
    have hj₆ : j ≤ 6 := Nat.le_of_lt_succ (mem_range.mp hj)
    linarith only [hr j (by omega), mul_le_mul_of_nonneg_right hj' (hn (j+1)), h (j+1) (by omega)]
  have h₂ : ∑ k ∈ range 6, e (7+k) ≤ ∑ _k ∈ range 6, e 12 := by
    exact sum_le_sum fun j hj => h _ (by have := mem_range.mp hj; omega)
  rw [show 13 = 7 + 6 from rfl, sum_range_add]
  simp only [sum_const, card_range, nsmul_eq_mul] at h₁ h₂
  norm_num at h₁ h₂
  linarith only [h₁, h₂]

private theorem all_sum (s : Finset ι) (w : ι → ℝ) :
    ∏ j ∈ s, (1 + w j) = ∑ k ∈ range (s.card+1), coeff s w k := by
  rw [prod_one_add, sum_powerset]
  rfl

private theorem partial_sum (s : Finset ι) (w : ι → ℝ) :
    ∑ A ∈ s.powerset.filter (fun A => A.card ≤ 12), ∏ j ∈ A, w j =
      ∑ k ∈ range 13, coeff s w k := by
  let t := s.powerset.filter (fun A => A.card ≤ 12)
  have ht : ∀ A ∈ t, A.card ∈ range 13 := fun A ha =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) ht]
  apply sum_congr rfl
  intro k hk
  have hh : t.filter (fun A => A.card = k) = powersetCard k s := by
    ext A
    simp only [t, mem_filter, mem_powerset, mem_powersetCard]
    have hk' := mem_range.mp hk
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  rw [hh]
  rfl

private theorem tilt (s : Finset ι) (w : ι → ℝ) (x : ℝ) (k : ℕ) :
    coeff s (fun j => x * w j) k = x ^ k * coeff s w k := by
  unfold coeff
  rw [mul_sum]
  exact sum_congr rfl fun A ha => by
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ha).2]

private theorem product_tail {s : Finset ι} {w : ι → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    (hcard : 12 ≤ s.card) (hc : coeff s w 12 ≤ coeff s w 11) :
    ∏ j ∈ s, (1+w j) ≤ ∑ k ∈ range 13, coeff s w k + 72 / 13 * coeff s w 12 := by
  rw [all_sum]
  apply tail _ (coeff_nn hw)
  intro j hj
  have h := ratio hw 11 j (by omega)
  norm_num at h
  apply le_of_mul_le_mul_right _ (coeff_pos hw (show 11 ≤ s.card by omega))
  linarith only [h, mul_le_mul_of_nonneg_right hc (coeff_nn hw j)]

private theorem product_peak {s : Finset ι} {w : ι → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    (hcard : 12 ≤ s.card) (hc : coeff s w 12 = coeff s w 11) :
    ∏ j ∈ s, (1+w j) ≤ 16 * coeff s w 12 := by
  have h : ∑ k ∈ range 13, coeff s w k ≤ 121 / 12 * coeff s w 12 := by
    apply front _ (coeff_nn hw)
    intro j hj
    have h := ratio hw j 11 hj
    norm_num at h
    rw [← hc] at h
    apply le_of_mul_le_mul_right _ (coeff_pos hw hcard)
    linarith only [h]
  linarith only [product_tail hw hcard hc.le, h, coeff_nn hw 12]

theorem truncate (s : Finset ι) (w : ι → ℝ) (target : ℝ) (hw : ∀ j ∈ s, 0 < w j)
    (h : ∀ x : ℝ, 0 < x → x ≤ 1 → target * x ^ 12 ≤ ∏ j ∈ s, (1 + x * w j)) :
    target ≤ 16 * ∑ A ∈ s.powerset.filter (fun A => A.card ≤ 12), ∏ j ∈ A, w j := by
  rw [partial_sum]
  have h1 : target ≤ ∏ j ∈ s, (1 + w j) := by simpa using h 1 one_pos le_rfl
  have nn : 0 ≤ ∑ k ∈ range 13, coeff s w k := sum_nonneg fun k _ => coeff_nn hw k
  by_cases hcard : 12 ≤ s.card
  · have hs : coeff s w 12 ≤ ∑ k ∈ range 13, coeff s w k :=
      single_le_sum (f := coeff s w) (fun k _ => coeff_nn hw k) (mem_range.mpr (by decide))
    rcases le_or_gt (coeff s w 12) (coeff s w 11) with hc|hc
    · linarith only [h1, product_tail hw hcard hc, nn, hs]
    let x := coeff s w 11 / coeff s w 12
    have hp := coeff_pos hw hcard
    have hx : 0 < x := div_pos (coeff_pos hw (show 11 ≤ s.card by omega)) hp
    have hx1 : x ≤ 1 := (div_le_one hp).mpr hc.le
    have he : coeff s (fun j => x * w j) 12 = coeff s (fun j => x * w j) 11 := by
      rw [tilt, tilt, pow_succ, mul_assoc, show x * coeff s w 12 = coeff s w 11 from
        div_mul_cancel₀ _ hp.ne']
    have hw' : ∀ j ∈ s, 0 < x * w j := fun j hj => mul_pos hx (hw j hj)
    have ht := (h x hx hx1).trans (product_peak hw' hcard he)
    rw [tilt, mul_left_comm, mul_comm target] at ht
    exact (le_of_mul_le_mul_left ht (pow_pos hx _)).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  · rw [all_sum] at h1
    have sub : range (s.card+1) ⊆ range 13 := range_mono (by omega)
    have ht := h1.trans (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => coeff_nn hw j))
    linarith only [ht, nn]

end AkitaOriginal.Stock.ShortProduct
