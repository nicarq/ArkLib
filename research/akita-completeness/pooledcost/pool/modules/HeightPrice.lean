import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.HeightPrice

def budget (a b x : ℚ) : ℚ := a - b * x

variable {a b k c w x W z : ℚ}

theorem endpoint (lo : (200 : ℚ) ≤ x) (hi : x ≤ 1557) (stop : 1557 < k)
    (left : 0 < budget a b 200) (right : 0 < budget a b 1557) :
    ∃ t ∈ ({200, 1557} : Finset ℚ),
      0 < (k - t) / budget a b t ∧
      (k - t) / budget a b t ≤ (k - x) / budget a b x := by
  have pos : 0 < budget a b x := by
    unfold budget at *
    rcases le_total b 0 with h | h
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr lo)]
    · nlinarith [mul_nonneg h (sub_nonneg.mpr hi)]
  rcases le_total a (b * k) with h | h
  · refine ⟨200, by simp, div_pos (by linarith) left, (div_le_div_iff₀ left pos).mpr ?_⟩
    unfold budget
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr lo)]
  · refine ⟨1557, by simp, div_pos (by linarith) right, (div_le_div_iff₀ right pos).mpr ?_⟩
    unfold budget
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi)]

theorem price (positive : 0 < w) (weight : w ≤ W)
    (lo : (200 : ℚ) ≤ x) (hi : x ≤ 1557)
    (base : ∀ t : ℚ, 200 ≤ t → t ≤ 1557 → 0 < budget a b t)
    (jump : alpha * w < c → 1557 < k ∧ k - x ≤ z ∧
      ∀ t ∈ ({200, 1557} : Finset ℚ),
        5000 * (5 * c - 3 * w) * budget a b t ^ 6 ≤ 37 * w * (k - t) ^ 6) :
    max (c - alpha * W) 0 ≤ beta * W * (z / budget a b x) ^ 6 := by
  have ha : 0 < alpha := by norm_num [alpha]
  have hb : 0 < beta := by norm_num [beta]
  have hr := mul_le_mul_of_nonneg_left weight ha.le
  have hl := base 200 le_rfl (by norm_num)
  have hu := base 1557 (by norm_num) le_rfl
  have pn : 0 ≤ beta * W * (z / budget a b x) ^ 6 :=
    mul_nonneg (mul_pos hb (positive.trans_le weight)).le (by positivity)
  refine max_le ?_ pn
  rcases le_or_gt c (alpha * w) with h | h
  · exact (sub_nonpos.mpr (h.trans hr)).trans pn
  obtain ⟨hk, hz, hcost⟩ := jump h
  obtain ⟨t, ht, hp, hq⟩ := endpoint lo hi hk hl hu
  have htpos : 0 < budget a b t := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hm := hq.trans (div_le_div_of_nonneg_right hz (base x lo hi).le)
  calc
    _ ≤ c - alpha * w := sub_le_sub_left hr c
    _ ≤ beta * w * ((k - t) / budget a b t) ^ 6 := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos htpos _)]
      unfold alpha beta
      linarith only [hcost t ht]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left weight hb.le)
      (pow_le_pow_left₀ hp.le hm _) (by positivity) (mul_pos hb (positive.trans_le weight)).le

end PooledCost.HeightPrice
