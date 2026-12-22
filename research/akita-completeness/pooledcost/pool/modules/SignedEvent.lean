import Pool.IndicatorAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PooledCost.SignedEvent

variable {n : ℕ}

structure Columns (size : ℕ) where
  score : Fin size → ℚ
  total : Fin size → ℚ
  weight : Fin size → Fin 240 → ℚ
  quote : Fin size → Fin 240 → ℚ
  minor : Fin size → Fin 240 → ℚ
  loss : Fin size → Fin 240 → ℚ

def hit (x : ℚ) : ℚ := if 1480 < x then 1 else 0

def deficit (x : ℚ) : ℚ := max (1 - x) 0

def net (c : Columns n) (k : ℚ) (i : Fin n) : ℚ :=
  ∑ j, (c.minor i j - c.loss i j - k * deficit (c.weight i j))

structure Fits (w : Raw n) (c : Columns n) (k b a : ℚ) : Prop where
  k0 : 0 ≤ k
  b0 : 0 < b
  b1 : b ≤ 1480
  u0 : ∀ i, 0 ≤ c.total i
  u1 : ∀ i, c.total i * 345 ≤ 850000
  avg : mean w c.total * 345 ≤ 590000
  w0 : ∀ i j, 0 ≤ c.weight i j
  f0 : ∀ i j, 0 ≤ c.quote i j
  l0 : ∀ i j, 0 ≤ c.loss i j
  bound : ∀ i j, c.minor i j ≤ k
  compare : ∀ i j, c.minor i j - c.loss i j ≤ c.quote i j
  bill : ∀ i, b + 2400 ≤ c.score i ∨
    ∑ j, c.weight i j * c.quote i j ≤ c.total i * (c.score i - b)
  minor_mean : ∀ j, a ≤ mean w fun i => c.minor i j
  loss_mean : ∀ j, mean w (fun i => c.loss i j) ≤ 3863
  deficit_mean : ∀ j, mean w (fun i => deficit (c.weight i j)) ≤ 1 / 400

theorem price (x e z f k : ℚ) (hk : 0 ≤ k) (hx : x ≤ k) (he : 0 ≤ e)
    (hz : 0 ≤ z) (hf : 0 ≤ f) (h : x - e ≤ f) :
    x - e - k * deficit z ≤ z * f := by
  rcases le_total z 1 with hz' | hz'
  · rw [deficit, max_eq_left (sub_nonneg.mpr hz')]
    have hh := mul_le_mul_of_nonneg_left h hz
    have hq := mul_le_mul_of_nonneg_left (show x - e ≤ k by linarith) (sub_nonneg.mpr hz')
    linarith only [hh, hq]
  · exact le_trans (sub_le_self _ (mul_nonneg hk (le_max_right _ _)))
      (h.trans (le_mul_of_one_le_left hf hz'))

variable {w : Raw n} {c : Columns n} {k b a : ℚ}

theorem net_cap (h : Fits w c k b a) (i : Fin n) : net c k i ≤ 240 * k := by
  rw [net]
  calc
    _ ≤ ∑ _j : Fin 240, k := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact (sub_le_self _ (mul_nonneg h.k0 (le_max_right _ _))).trans
        ((sub_le_self _ (h.l0 i j)).trans (h.bound i j))
    _ = _ := by simp

theorem net_paid (h : Fits w c k b a) (i : Fin n) :
    net c k i ≤ ∑ j, c.weight i j * c.quote i j :=
  Finset.sum_le_sum (fun j _ => price _ _ _ _ _ h.k0 (h.bound i j) (h.l0 i j)
    (h.w0 i j) (h.f0 i j) (h.compare i j))

theorem tail (h : Fits w c k b a) (i : Fin n) :
    net c k i ≤ (1480 - b) * c.total i + (240 * k) * hit (c.score i) := by
  unfold hit
  split
  · rw [mul_one]
    exact (net_cap h i).trans (le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr h.b1) (h.u0 i)))
  · rename_i hn
    rcases h.bill i with ht | ht
    · linarith only [h.b0, hn, ht]
    rw [mul_zero, add_zero, mul_comm]
    exact (net_paid h i).trans (ht.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (le_of_not_gt hn) (le_refl b)) (h.u0 i)))

theorem excess (h : Fits w c k b a) (d : ℚ)
    (hd : 850000 ≤ 240 * d * 345) (hk : k ≤ d * (2400 + b - 1480)) (i : Fin n) :
    net c k i ≤ (1480 - b) * c.total i + (240 * d) * max (c.score i - 1480) 0 := by
  rcases h.bill i with ht | ht
  · have hv : 0 ≤ d := by linarith only [hd]
    have hx : 2400 + b - 1480 ≤ max (c.score i - 1480) 0 := by
      apply le_trans _ (le_max_left _ _)
      linarith only [ht]
    have hh := hk.trans (mul_le_mul_of_nonneg_left hx hv)
    have hu := mul_nonneg (sub_nonneg.mpr h.b1) (h.u0 i)
    linarith only [net_cap h i, hh, hu]
  · have hz : c.total i ≤ 240 * d := by linarith only [h.u1 i, hd]
    have he := mul_le_mul_of_nonneg_right hz (le_max_right (c.score i - 1480) 0)
    have hg := mul_le_mul_of_nonneg_left (le_max_left (c.score i - 1480) 0) (h.u0 i)
    linarith only [he, hg, ht, net_paid h i]

theorem average (h : Fits w c k b a) :
    240 * (a - 3863 - k / 400) ≤ mean w (net c k) := by
  have at_column (j : Fin 240) : a - 3863 - k / 400 ≤
      mean w (fun i => c.minor i j - c.loss i j - k * deficit (c.weight i j)) := by
    have low := h.minor_mean j
    have loss := h.loss_mean j
    have hole := mul_le_mul_of_nonneg_left (h.deficit_mean j) h.k0
    rw [← Independent.mean_scale] at hole
    simp only [mean, mul_sub, Finset.sum_sub_distrib] at low loss hole ⊢
    linarith only [low, loss, hole]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => at_column j
  simp only [mean, net, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hh ⊢
  rwa [Finset.sum_comm] at hh

theorem integrate (h : Fits w c k b a) (f : Fin n → ℚ) (r : ℚ)
    (hf : ∀ i, net c k i ≤ (1480 - b) * c.total i + r * f i) :
    240 * (a - 3863 - k / 400) - (1480 - b) * (590000 / 345) ≤ r * mean w f := by
  have hn : mean w (net c k) ≤ mean w (fun i => (1480 - b) * c.total i + r * f i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (w.nonneg i)
  rw [Independent.mean_add, Independent.mean_scale, Independent.mean_scale] at hn
  have hu : mean w c.total ≤ 590000 / 345 := by linarith only [h.avg]
  have hx := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h.b1)
  linarith only [average h, hn, hx]

theorem original (w : Raw n) (c : Columns n) (h : Fits w c 130000 1030 43132) :
    27 / 100 < mean w (fun i => hit (c.score i)) ∧
    525 < mean w (fun i => max (c.score i - 1480) 0) := by
  have h1 := integrate h _ _ (tail h)
  have h2 := integrate h _ _ (excess h 67 (by norm_num) (by norm_num))
  constructor
  · linarith only [h1]
  · linarith only [h2]

theorem variable_energy (w : Raw n) (c : Columns n) (h : Fits w c 440000 400 23914) :
    25 / 1000 < mean w (fun i => hit (c.score i)) ∧
    33 < mean w (fun i => max (c.score i - 1480) 0) := by
  have h1 := integrate h _ _ (tail h)
  have h2 := integrate h _ _ (excess h 334 (by norm_num) (by norm_num))
  constructor
  · linarith only [h1]
  · linarith only [h2]

end PooledCost.SignedEvent
