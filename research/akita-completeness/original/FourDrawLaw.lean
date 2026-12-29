import DrawLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock
namespace FourDraw

variable {I : Type}

def sample (q x : I → ℝ) : ℕ → Finset I → ℝ
  | 0, _ => 1
  | k+1, s => ∑ i ∈ s, q i * x i ^ 34 * sample q x k (s.erase i)

def factor : ℕ → ℝ
  | 0 => 1
  | k+1 => (0.875 + ((k : ℝ)+1)*(2/65)) * factor k * (0.993 ^ k) ^ 34

theorem factor_pos (k : ℕ) : 0 < factor k := by
  induction k with
  | zero => simp [factor]
  | succ k ih => rw [factor]; positivity

theorem sample_pos (q x : I → ℝ) (hq : ∀ i, 1/78 ≤ q i) (k : ℕ) (s : Finset I) :
    0 ≤ sample q x k s := by
  induction k generalizing s with
  | zero => simp [sample]
  | succ k ih =>
    rw [sample]
    apply sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (by linarith [hq i]) (Even.pow_nonneg (by decide : Even 34) _))
      (ih _)

theorem tangent (m x : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x) (k : ℕ) :
    m^(k+1) + ((k : ℝ)+1) * m^k * (x-m) ≤ x^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_left ih hx
    have z := mul_nonneg (pow_nonneg hm k) (sq_nonneg (x-m))
    have v := mul_nonneg (show (0:ℝ) ≤ k by positivity) z
    simp only [pow_succ] at h ⊢
    linarith only [h, z, v]

theorem convex (s : Finset I) (q x : I → ℝ) (m : ℝ)
    (hq : ∀ i, 1/78 ≤ q i) (hx : ∀ i, 0.41 ≤ x i)
    (hm : 0 ≤ m) (hs : (∑ i ∈ s, q i)*m ≤ ∑ i ∈ s, q i*x i) :
    (∑ i ∈ s, q i)*m^34 ≤ ∑ i ∈ s, q i*x i^34 := by
  let t := (33+1 : ℝ) * m^33
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hs) (show 0 ≤ t from ht)
  have h : (∑ i ∈ s, (q i*m^34 + t * (q i*x i - q i*m))) ≤
      ∑ i ∈ s, q i * x i^34 := by
    apply sum_le_sum
    intro i _
    have hi := mul_le_mul_of_nonneg_left (tangent m (x i) hm (by linarith [hx i]) 33)
      (show 0 ≤ q i by linarith [hq i])
    norm_num at hi
    unfold t
    linarith only [hi]
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, ← sum_mul] at h
  linarith only [h, ht']

theorem interval (x m : ℝ) (hm : 0 ≤ m) (h : 1.19*m ≤ x) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 1.14*m ≤ x*r^3 ∧
      (r = 0.41 ∨ (2/65)*(x-m) ≤ 0.875*(1-r)*m) := by
  by_cases h₁ : x ≤ 1.3*m
  · refine ⟨0.989, by norm_num, by norm_num, ?_, Or.inr ?_⟩ <;> linarith
  by_cases h₂ : x ≤ 2*m
  · refine ⟨0.964, by norm_num, by norm_num, ?_, Or.inr ?_⟩ <;> linarith
  by_cases h₃ : x ≤ 5*m
  · refine ⟨0.859, by norm_num, by norm_num, ?_, Or.inr ?_⟩ <;> linarith
  by_cases h₄ : x ≤ 10*m
  · refine ⟨0.683, by norm_num, by norm_num, ?_, Or.inr ?_⟩ <;> linarith
  by_cases h₅ : x ≤ 15*m
  · refine ⟨0.507, by norm_num, by norm_num, ?_, Or.inr ?_⟩ <;> linarith
  by_cases h₆ : x ≤ 17*m
  · refine ⟨0.437, by norm_num, by norm_num, ?_, Or.inr ?_⟩ <;> linarith
  exact ⟨0.41, by norm_num, by norm_num, by linarith, Or.inl rfl⟩

theorem residual (s : Finset I) (q x : I → ℝ) (m r : ℝ)
    (hq : ∀ i, 1/78 ≤ q i) (hx : ∀ i, 0.41 ≤ x i)
    (hu : ∀ i, q i ≤ 2/65) (hm : 0 ≤ m) (hm' : m ≤ 1) (hr : r ≤ 1)
    (hs : (∑ i ∈ s, q i)*m ≤ ∑ i ∈ s, q i*x i)
    (j : I) (hj : j ∈ s) (hs' : 0.875 ≤ ∑ i ∈ s.erase j, q i)
    (h : r = 0.41 ∨ (2/65)*(x j-m) ≤ 0.875*(1-r)*m) :
    (∑ i ∈ s.erase j, q i)*(r*m) ≤ ∑ i ∈ s.erase j, q i*x i := by
  have hp : 0 ≤ q j := by linarith [hq j]
  rcases h with h | h
  · rw [sum_mul, h]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [hx i])
      (by linarith [hq i])
  rw [← add_sum_erase s q hj, ← add_sum_erase s (fun i => q i*x i) hj] at hs
  have hz := mul_le_mul_of_nonneg_right hs' (mul_nonneg (sub_nonneg.mpr hr) hm)
  rcases le_total (x j) m with h₁ | h₁
  · have hn := mul_nonneg (by linarith only [hs'] : 0 ≤ ∑ i ∈ s.erase j, q i)
      (mul_nonneg (sub_nonneg.mpr hr) hm)
    linarith only [mul_le_mul_of_nonneg_left h₁ hp, hn, hs]
  · linarith only [mul_le_mul_of_nonneg_right (hu j) (sub_nonneg.mpr h₁), h, hz, hs]

theorem expensive (k : ℕ) (hk : k ≤ 3) (m q x r : ℝ)
    (hq : 1/78 ≤ q) (hm : 0 ≤ m) (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 ≤ x)
    (hh : 1.14*m ≤ x*r^3) :
    factor (k+1)*(m^(k+1))^34 ≤ q*x^34*(factor k*((r*m)^k)^34) := by
  have hf := factor_pos k
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have he := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' hk) hx)
  have hl := mul_le_mul_of_nonneg_right he (pow_nonneg hm k)
  have h : 1.14*m^(k+1) ≤ x*(r*m)^k := by
    rw [pow_succ, mul_pow]
    linarith only [hl]
  have hu : factor (k+1) ≤ factor k := by
    rw [factor]
    have hw : (0.875+((k:ℝ)+1)*(2/65)) ≤ 1 := by linarith
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))).trans
      (mul_le_of_le_one_left hf.le hw)
  have hw : factor (k+1) ≤ factor k * q * 1.14^34 := by
    rw [mul_assoc]
    exact hu.trans (le_mul_of_one_le_right hf.le (by linarith only [hq]))
  calc
    _ ≤ (factor k*q*1.14^34)*(m^(k+1))^34 :=
          mul_le_mul_of_nonneg_right hw (by positivity)
    _ = factor k*q*(1.14*m^(k+1))^34 := by rw [mul_pow 1.14, mul_assoc]
    _ ≤ factor k*q*(x*(r*m)^k)^34 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 34)
            (mul_nonneg hf.le (by linarith only [hq]))
    _ = _ := by rw [mul_pow x]; ring

theorem floor_price (q x : I → ℝ)
    (hq : ∀ i, 1/78 ≤ q i) (hu : ∀ i, q i ≤ 2/65) (hx : ∀ i, 0.41 ≤ x i)
    (k : ℕ) (hk : k ≤ 4) (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) (s : Finset I)
    (hw : 0.875 + (k:ℝ)*(2/65) ≤ ∑ i ∈ s, q i)
    (hs : (∑ i ∈ s, q i)*m ≤ ∑ i ∈ s, q i*x i) :
    factor k*(m^k)^34 ≤ sample q x k s := by
  induction k generalizing s m with
  | zero => simp [factor, sample]
  | succ k ih =>
    have hk' : k ≤ 3 := by omega
    push_cast at hw
    have w : ∀ i ∈ s, 0.875+(k:ℝ)*(2/65) ≤ ∑ j ∈ s.erase i, q j := by
      intro i hi
      rw [← add_sum_erase s q hi] at hw
      linarith only [hw, hu i]
    have r' : ∀ i ∈ s, 0.875 ≤ ∑ j ∈ s.erase i, q j := by
      intro i hi
      linarith only [w i hi, Nat.cast_nonneg (α := ℝ) k]
    rw [sample]
    by_cases h : ∃ i ∈ s, 1.19*m ≤ x i
    · obtain ⟨i, hi, hv⟩ := h
      obtain ⟨r, hr, hr', hl, hh⟩ := interval _ _ hm hv
      have hrem := residual s q x m r hq hx hu hm hm' hr' hs i hi (r' i hi) hh
      refine (expensive k hk' m (q i) (x i) r (hq i) hm hr hr'
        (by linarith [hx i]) hl).trans ?_
      have ht := ih (by omega) (r*m) (by positivity) ((mul_le_of_le_one_left hm hr').trans hm')
        (s.erase i) (w i hi) hrem
      have pos : ∀ j, 0 ≤ q j*x j^34 :=
        fun j => mul_nonneg (by linarith [hq j]) (Even.pow_nonneg (by decide : Even 34) _)
      exact (mul_le_mul_of_nonneg_left ht (pos i)).trans
        (single_le_sum (fun j _ => mul_nonneg (pos j) (sample_pos q x hq k _)) hi)
    · push Not at h
      let t := factor k*((0.993*m)^k)^34
      have ht : 0 ≤ t := mul_nonneg (factor_pos k).le (by positivity)
      have hf := mul_le_mul_of_nonneg_right hw (show 0 ≤ m^34 by positivity)
      have hc := hf.trans (convex s q x m hq hx hm hs)
      calc
        _ = ((0.875+((k:ℝ)+1)*(2/65))*m^34)*t := by
          unfold t
          rw [factor, pow_succ m, mul_pow 0.993, mul_pow (m^k), mul_pow (0.993^k)]
          ring
        _ ≤ (∑ i ∈ s, q i*x i^34)*t := mul_le_mul_of_nonneg_right hc ht
        _ ≤ _ := by
          rw [sum_mul]
          apply sum_le_sum
          intro i hi
          have hrem := residual s q x m 0.993 hq hx hu hm hm' (by norm_num)
            hs i hi (r' i hi) (Or.inr (by linarith only [h i hi, hm]))
          have hti := ih (by omega) (0.993*m) (by positivity) (by linarith)
            (s.erase i) (w i hi) hrem
          exact mul_le_mul_of_nonneg_left hti
            (mul_nonneg (by linarith [hq i]) (Even.pow_nonneg (by decide : Even 34) _))

theorem sample_lower (s : Finset I) (q x : I → ℝ)
    (hq : ∀ i, 1/78 ≤ q i) (hu : ∀ i, q i ≤ 2/65) (hx : ∀ i, 0.41 ≤ x i)
    (hw : ∑ i ∈ s, q i = 1) (hs : 1 ≤ ∑ i ∈ s, q i * x i) :
    0.17 ≤ sample q x 4 s := by
  have hc : (0.17:ℝ) ≤ factor 4 := by norm_num [factor]
  have h := floor_price q x hq hu hx 4 le_rfl 1 (by norm_num) le_rfl s
    (by rw [hw]; norm_num) (by simpa only [hw, mul_one] using hs)
  simpa only [one_pow, mul_one] using (show 0.17 ≤ factor 4 * ((1:ℝ)^4)^34 by
    simpa only [one_pow, mul_one] using hc).trans h

abbrev Row := Fin 64
abbrev Prices := Fin 8 → Row → ℝ

def weight (i : Row) : ℝ := if i.val < 10 then 2/65 else 1/78

theorem weight_lo (i : Row) : 1/78 ≤ weight i := by unfold weight; split <;> norm_num
theorem weight_hi (i : Row) : weight i ≤ 2/65 := by unfold weight; split <;> norm_num

theorem weight_sum : ∑ i, weight i = 1 := by
  have h : ({i : Fin 64 | i.val < 10} : Finset (Fin 64)).card = 10 := by decide
  have ht : ∀ i : Row, weight i = 1/78 + if i.val < 10 then 7/390 else 0 := by
    intro i
    unfold weight
    split <;> norm_num
  simp_rw [ht]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, h, card_univ, Fintype.card_fin]
  norm_num

def adjusted (p : Row → ℝ) (i : Row) :=
  max 0.41 (p i / (62.4 * weight i))

def total (p : Prices) : ℝ := ∑ j, ∑ i, p j i

def price (p : Prices) : ℝ :=
  ∑ j, sample weight (adjusted (p j)) 4 univ

theorem group_bound (p : Row → ℝ) (h : 62.4 ≤ ∑ i, p i) :
    0.17 ≤ sample weight (adjusted p) 4 univ := by
  apply sample_lower _ weight _ weight_lo weight_hi (fun _ => le_max_left _ _) weight_sum
  have h' : (∑ i, p i) ≤ 62.4 * ∑ i, weight i * adjusted p i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hi : 0 < weight i := by linarith [weight_lo i]
    rw [← mul_assoc]
    exact (div_le_iff₀' (by positivity : 0 < 62.4 * weight i)).mp (le_max_right _ _)
  change 1 ≤ ∑ i, weight i * adjusted p i
  linarith only [h, h']

theorem charge (p : Prices) (P : Prop) (h : P → 499.2 < total p) :
    0.17 * flag P ≤ price p := by
  have hf : ∀ j, 0 ≤ sample weight (adjusted (p j)) 4 univ :=
    fun _ => sample_pos _ _ weight_lo _ _
  by_cases ht : P
  · have he : ∃ j, 62.4 ≤ ∑ i, p j i := by
      by_contra! h'
      have hz : total p ≤ ∑ _j : Fin 8, (62.4:ℝ) :=
        sum_le_sum fun j _ => (h' j).le
      norm_num at hz
      linarith [h ht]
    obtain ⟨j, hj⟩ := he
    simp only [flag, ht, ↓reduceIte, mul_one]
    exact (group_bound _ hj).trans (single_le_sum (fun i _ => hf i) (mem_univ j))
  · simp only [flag, ht, ↓reduceIte, mul_zero]
    exact sum_nonneg (fun i _ => hf i)

abbrev Schedule := FreshDraw → BeforeOpening → Endpoint → Prices

def integral (f : Coefficients) (r : Query) (P : Schedule) :=
  mean fun d => mean fun p =>
    paid (fun b => price (P d b p)) (beforeOpening f r d)

theorem third_of_four (f : Coefficients) (r : Query) (P : Schedule)
    (covers : ∀ d b, beforeOpening f r d = some b → ∀ p,
      admission 3 (b.output p) < 1 / 40 → 499.2 < total (P d b p))
    (bound : integral f r P ≤ 0.17 * (0.992 / 2 ^ 136)) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  have h : 0.17 * (0.992 * exceptional f r 3) ≤ integral f r P := by
    refine (mul_le_mul_of_nonneg_left (fresh_exceptional f r) (by norm_num : (0:ℝ) ≤ 0.17)).trans ?_
    unfold drawMass integral
    rw [← mean_scale]
    apply mean_mono
    intro d
    rw [← mean_scale]
    apply mean_mono
    intro p
    cases he : beforeOpening f r d with
    | none => simp [paid]
    | some b =>
      exact charge (P d b p) _ (covers d b he p)
  linarith only [h, bound]

end FourDraw
end AkitaOriginal.Stock
