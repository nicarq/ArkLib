import Pool.ColexOffset
import Pool.SevenSupport
import Pool.MaskParity

namespace PooledCost.EightLane

open Finset Independent

theorem pivot_rate (s : Finset (Finset (Fin 128))) (p : Finset (Fin 128))
    (hp : p.card = 8) (h : ∀ t ∈ s, t.card = 31)
    (pivot : Set.InjOn (fun t => t \ p) ↑s) : 1000 * s.card ≤ 235 * 2^98 := by
  let b := fun j => powersetCard (j+23) pᶜ
  have hsub : Set.MapsTo (fun t => t \ p) ↑s ↑((range 9).biUnion b) := by
    intro t ht
    have ht' := h t ht
    have eq := card_sdiff_add_card_inter t p
    have hi := card_le_card (inter_subset_right (s₁ := t) (s₂ := p))
    refine mem_biUnion.mpr ⟨(t \ p).card - 23, mem_range.mpr (by omega), ?_⟩
    apply mem_powersetCard.mpr
    exact ⟨fun _ hm => mem_compl.mpr (mem_sdiff.mp hm).2, by dsimp; omega⟩
  have hc : pᶜ.card = 120 := by rw [card_compl, hp, Fintype.card_fin]
  calc
    _ ≤ 1000 * ((range 9).biUnion b).card := Nat.mul_le_mul_left _ (card_le_card_of_injOn _ hsub pivot)
    _ ≤ 1000 * ∑ j ∈ range 9, (b j).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = 1000 * ∑ j ∈ range 9, Nat.choose 120 (j+23) := by simp only [b, card_powersetCard, hc]
    _ ≤ _ := by
      simp only [sum_range_succ, sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
      decide

variable {n : ℕ}

theorem omission (w : Raw n) (gain x y : Fin n → ℚ) (a b u v c : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : mean w x ≤ u) (hy : mean w y ≤ v)
    (h : ∀ i, c ≤ gain i + a*x i + b*y i) :
    c - a*u - b*v ≤ mean w gain := by
  have sum : mean w (fun _ => c) ≤ mean w (fun i => gain i + a*x i + b*y i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)
  rw [mean_const,mean_add,mean_add,mean_scale,mean_scale] at sum
  linarith only [sum,mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

theorem lane (w : Raw n) (benefit count present : Fin n → ℚ)
    (h : ∀ i, 1608 * present i + 551 * count i ≤ benefit i)
    (hp : 765/1000 ≤ mean w present) (hc : 1999/1000 ≤ mean w count) :
    2331 ≤ mean w benefit := by
  have sum : mean w (fun i => 1608 * present i + 551 * count i) ≤ mean w benefit :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)
  rw [mean_add,mean_scale,mean_scale] at sum
  linarith only [hp,hc,sum]

theorem four (w : Raw n) (gain : Fin n → ℚ) (benefit : Fin 4 → Fin n → ℚ)
    (h : ∀ i, ∑ j, benefit j i ≤ 4 * gain i)
    (floor : ∀ j, 2310 ≤ mean w (benefit j)) :
    2310 ≤ mean w gain := by
  have sum : mean w (fun i => ∑ j, benefit j i) ≤ mean w (fun i => 4 * gain i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)
  rw [mean_scale] at sum
  have lo : ∑ _ : Fin 4, (2310 : ℚ) ≤ ∑ j, mean w (benefit j) :=
    sum_le_sum fun j _ => floor j
  have e : mean w (fun i => ∑ j, benefit j i) = ∑ j, mean w (benefit j) := by
    simp only [mean, Finset.mul_sum]
    rw [sum_comm]
  rw [e] at sum
  norm_num at lo
  linarith only [lo,sum]

theorem ordinary (w : Raw n) (gain carry : Fin n → ℚ)
    (hc : mean w carry ≤ 296001/10^6)
    (h : ∀ i, 3220 ≤ gain i + 3220 * carry i) : 2266 ≤ mean w gain := by
  have sum : mean w (fun _ => 3220) ≤ mean w (fun i => gain i + 3220 * carry i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)
  rw [mean_const,mean_add,mean_scale] at sum
  linarith only [hc,sum]

theorem consistency (w : Raw n) (gain carry extra : Fin n → ℚ)
    (hc : mean w carry ≤ 296001/10^6) (he : mean w extra ≤ 62501/10^6)
    (h : ∀ i, 3220 ≤ gain i + 3220 * carry i + 3220 * extra i) :
    2065 ≤ mean w gain :=
  le_trans (by norm_num) (omission w gain carry extra 3220 3220 _ _ _
    (by norm_num) (by norm_num) hc he h)

end PooledCost.EightLane
