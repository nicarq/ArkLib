import Pool.ProjectionMultiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.GridSupport

open ImageReserve

def rising (v : ℚ) : ℚ := baseline + (5*v-4)*(1-baseline) + 5*rate*v

def upper (v : ℚ) : ℚ := 1 + 269/40*(v-99/100)

def Offers (v a : ℚ) : Prop :=
  0 ≤ a ∧ (v ≤ 4/5 → rate*v ≤ (1-v)*(a-baseline)) ∧ rising v ≤ a ∧ upper v ≤ a

theorem positive_margin : 0 ≤ 1-baseline-4*rate := by
  norm_num [baseline, rate, scale, gamma, beta, alpha, gap]

theorem low_rising (v a : ℚ) (hv : v ≤ 4/5)
    (low : rate*v ≤ (1-v)*(a-baseline)) : rising v ≤ a := by
  have h : 0 ≤ (1-baseline)*(1-v)-rate*v := by
    linarith only [mul_nonneg positive_margin
      (show 0 ≤ 1-v by linarith only [hv]),
      mul_nonneg rate_positive.le (show 0 ≤ 4-5*v by linarith only [hv])]
  apply le_of_mul_le_mul_left _ (show 0 < 1-v by linarith only [hv])
  unfold rising
  linarith only [low, mul_nonneg (show 0 ≤ 4-5*v by linarith only [hv]) h]

theorem tangent (v a x : ℚ) (hx : x ≤ 4/5) (h : Offers v a) :
    rate*(v-x^2) ≤ (1-x)^2*(a-baseline) := by
  rcases le_total v (4/5) with small | big
  · apply le_of_mul_le_mul_left _ (show 0 < 1-v by linarith only [small])
    linarith only [mul_le_mul_of_nonneg_left (h.2.1 small) (sq_nonneg (1-x)),
      mul_nonneg rate_positive.le (sq_nonneg (v-x))]
  have ext : rate*(25*v-16) ≤ a-baseline := by
    have hr := h.2.2.1
    unfold rising at hr
    linarith only [hr, mul_nonneg positive_margin
      (show 0 ≤ 5*v-4 by linarith only [big])]
  have slope : 0 ≤ 25*(1-x)^2-1 := by
    linarith only [hx,sq_nonneg (4/5-x)]
  linarith only [mul_le_mul_of_nonneg_left ext (sq_nonneg (1-x)),
    mul_nonneg rate_positive.le (mul_nonneg (sub_nonneg.mpr big) slope),
    mul_nonneg rate_positive.le (sq_nonneg (4/5-x))]

theorem combine {I : Type} [Fintype I] (w v a : I → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (h : ∀ i, Offers (v i) (a i)) :
    Offers (∑ i, w i*v i) (∑ i, w i*a i) := by
  have line (s t : ℚ) (hl : ∀ i, s*v i+t ≤ a i) :
      s*(∑ i, w i*v i)+t ≤ ∑ i, w i*a i := by
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (hl i) (hw i))
    simp_rw [mul_add, mul_left_comm (w _) s] at hsum
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs, one_mul] at hsum
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (h i).1), ?_, ?_, ?_⟩
  · intro hx
    let x := ∑ i, w i*v i
    have summands (i : I) :
        rate*(w i*v i) - rate*x^2*w i ≤ (1-x)^2*(w i*a i) - (1-x)^2*baseline*w i := by
      linarith only [mul_le_mul_of_nonneg_left (tangent _ _ x hx (h i)) (hw i)]
    have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => summands i)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hs] at total
    apply le_of_mul_le_mul_left _ (show 0 < 1-x by change x ≤ 4/5 at hx; linarith only [hx])
    dsimp [x] at *
    linarith only [total]
  · have each (i : I) : (5*(1-baseline)+5*rate)*v i + (5*baseline-4) ≤ a i := by
      have r := (h i).2.2.1
      unfold rising at r
      linarith only [r]
    unfold rising
    linarith only [line _ _ each]
  · have each (i : I) : 269/40*v i + (1-269/40*(99/100)) ≤ a i := by
      have r := (h i).2.2.2
      unfold upper at r
      linarith only [r]
    unfold upper
    linarith only [line _ _ each]

theorem covered (x a : ℚ) (h : Offers x a) : Covered x a := by
  refine ⟨h.1,h.2.1,?_⟩
  intro lo _
  have r := h.2.2.1
  unfold rising at r
  linarith only [r, mul_nonneg (show 0 ≤ 5*x-4 by linarith only [lo]) positive_margin,
    mul_nonneg (show 0 ≤ 5*x-4 by linarith only [lo]) rate_positive.le]

theorem charge (x a y u : ℚ) (h : Offers x a) (hy : y ≤ 1)
    (line : x < 99/100 → (1-x)*(y-baseline) ≤ rate*x+u) :
    y ≤ a + multiplier x*u := by
  unfold multiplier
  split
  · rename_i high
    have r := h.2.2.2
    unfold upper at r
    linarith only [high,r,hy]
  rename_i high
  have budget := line (lt_of_not_ge high)
  split
  · rename_i low
    have pos : 0 < 1-x := by linarith only [low]
    rw [div_mul_eq_mul_div, one_mul, ← sub_le_iff_le_add', le_div_iff₀ pos]
    linarith only [budget,h.2.1 low]
  rename_i low
  have r := h.2.2.1
  unfold rising at r
  linarith only [r, budget, mul_nonneg (show 0 ≤ 5*x-4 by linarith only [low])
    (sub_nonneg.mpr hy)]

end PooledCost.GridSupport
