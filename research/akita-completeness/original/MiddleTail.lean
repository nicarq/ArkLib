import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section

namespace AkitaOriginal.MiddleTail

def rise (h x : ℝ) : ℝ := max (x - h) 0

def hinge (h x : ℝ) : ℝ := rise h x ^ 2

def mix (a t c x : ℝ) : ℝ :=
  c ^ 2 * hinge a x + (1 - c ^ 2) * hinge t x +
    (2 * c * (1 - c) * (t - a)) * rise t x

variable {a t c h x : ℝ}

theorem mix_eq (hlin : h = t - c * (t - a)) (hat : a ≤ t) (hc : 0 ≤ c)
    (hs : x = a ∨ t ≤ x) (hu : c ≤ 1) : hinge h x = mix a t c x := by
  have hth : h ≤ t := by rw [hlin]; exact sub_le_self _ (mul_nonneg hc (sub_nonneg.mpr hat))
  have hah : a ≤ h := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hat)]
  rcases hs with rfl | htx
  · simp [hinge, rise, mix, max_eq_right (sub_nonpos.mpr hah), max_eq_right (sub_nonpos.mpr hat)]
  simp only [mix, hinge, rise, max_eq_left (sub_nonneg.mpr htx),
    max_eq_left (sub_nonneg.mpr (hat.trans htx)),
    max_eq_left (sub_nonneg.mpr (hth.trans htx))]
  rw [hlin]
  ring

theorem mix_le (hlin : h = t - c * (t - a)) (hat : a ≤ t) (hc : 0 ≤ c)
    (hu : c ≤ 1) : hinge h x ≤ mix a t c x := by
  rcases le_total t x with htx | hxt
  · exact (mix_eq hlin hat hc (.inr htx) hu).le
  have hpos : 0 ≤ c * rise a x := mul_nonneg hc (le_max_right _ _)
  have h1 : x - h ≤ c * (x - a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hxt)]
  have h2 : rise h x ≤ c * rise a x :=
    max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)) hpos
  have ht : rise t x = 0 := max_eq_right (sub_nonpos.mpr hxt)
  simp only [mix, hinge, ht, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) h2 _

variable {I J : Type*} [Fintype I] [Fintype J]

def avg (p u : I → ℝ) (g : ℝ → ℝ) : ℝ := ∑ i, p i * g (u i)

def moment (p u : I → ℝ) (m : ℝ) : ℝ := avg p u fun z => (z - m) ^ 2

theorem shift {p u : I → ℝ} {m : ℝ}
    (hp : ∑ i, p i = 1) (hm : ∑ i, p i * u i = m) :
    moment p u h = moment p u m + (m - h)^2 := by
  calc
    _ = moment p u m + (2 * (m - h)) * (∑ i, p i * u i) +
        ((m - h)^2 - 2 * (m - h) * m) * ∑ i, p i := by
      simp only [moment, avg, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hp, hm]; ring

theorem avg_mix (p u : I → ℝ) :
    avg p u (mix a t c) = c^2 * avg p u (hinge a) +
    (1 - c^2) * avg p u (hinge t) +
    (2 * c * (1 - c) * (t - a)) * avg p u (rise t) := by
  simp only [mix, avg, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem first_piece {p u : I → ℝ} {q v : J → ℝ} {m b : ℝ}
    (hpn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (hm : ∑ i, p i * u i = m)
    (hq : ∑ i, q i = 1) (hb : ∑ i, q i * v i = b)
    (hmb : m ≤ b) (hv : moment p u m ≤ moment q v b)
    (hl : ∀ i, h ≤ v i) : avg p u (hinge h) ≤ avg q v (hinge h) := by
  have he : avg q v (hinge h) = moment q v h := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hinge, rise, max_eq_left (sub_nonneg.mpr (hl i))]
  rw [he, shift hq hb]
  rcases le_total m h with h1 | h1
  · refine le_trans (b := moment p u m) ?_ (hv.trans (le_add_of_nonneg_right (sq_nonneg _)))
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hpn i)
    rcases le_total (u i) h with h2 | h2
    · rw [hinge, rise, max_eq_right (sub_nonpos.mpr h2), zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [hinge, rise, max_eq_left (sub_nonneg.mpr h2)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h2) (sub_le_sub_left h1 _) _
  refine le_trans (b := moment p u h) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hpn i)
    rw [hinge, rise]
    rcases le_total (u i) h with h2 | h2
    · rw [max_eq_right (sub_nonpos.mpr h2), zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_left (sub_nonneg.mpr h2)]
  rw [shift hp hm]
  exact add_le_add hv (pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_sub hmb le_rfl) _)

theorem hinge_comparison {p u : I → ℝ} {q v : J → ℝ} {m b : ℝ}
    (hpn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (hm : ∑ i, p i * u i = m)
    (hq : ∑ i, q i = 1) (hb : ∑ i, q i * v i = b)
    (hmb : m ≤ b) (hv : moment p u m ≤ moment q v b) (hat : a < t)
    (hs : ∀ i, v i = a ∨ t ≤ v i)
    (hr : avg p u (rise t) ≤ avg q v (rise t))
    (ht : ∀ z, t ≤ z → avg p u (hinge z) ≤ avg q v (hinge z)) (z : ℝ) :
    avg p u (hinge z) ≤ avg q v (hinge z) := by
  have ha : ∀ i, a ≤ v i := fun i => (hs i).elim (fun e => e.ge) hat.le.trans
  have h0 := fun s => first_piece hpn hp hm hq hb hmb hv (h := s)
  rcases le_total t z with htz | hzt
  · exact ht z htz
  rcases le_total z a with hza | haz
  · exact h0 z fun i => hza.trans (ha i)
  let r := (t - z) / (t - a)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hzt) (sub_nonneg.mpr hat.le)
  have hr1 : r ≤ 1 := (div_le_one (sub_pos.mpr hat)).mpr (sub_le_sub le_rfl haz)
  have hlin : z = t - r * (t - a) := by
    dsimp [r]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hat.ne')]
    ring
  calc
    _ ≤ avg p u (mix a t r) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (mix_le hlin hat.le hr0 hr1) (hpn i)
    _ ≤ avg q v (mix a t r) := by
      rw [avg_mix, avg_mix]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h0 a ha) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (ht t le_rfl) (by nlinarith)))
        (mul_le_mul_of_nonneg_left hr (mul_nonneg
          (mul_nonneg (by positivity) (sub_nonneg.mpr hr1)) (sub_nonneg.mpr hat.le)))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mix_eq hlin hat.le hr0 (hs i) hr1]

variable {K L : Type*} [Fintype K] [Fintype L]

theorem sum_hinge {p u : I → ℝ} {q v : J → ℝ} {r w : K → ℝ} {s y : L → ℝ}
    (hr : ∀ k, 0 ≤ r k) (hq : ∀ j, 0 ≤ q j)
    (hu : ∀ z, avg p u (hinge z) ≤ avg q v (hinge z))
    (hw : ∀ z, avg r w (hinge z) ≤ avg s y (hinge z)) (z : ℝ) :
    (∑ k, r k * ∑ i, p i * hinge z (u i + w k)) ≤
      ∑ j, q j * ∑ l, s l * hinge z (v j + y l) := by
  have move (b d : ℝ) : hinge z (b + d) = hinge (z - d) b := by
    unfold hinge rise
    rw [show b + d - z = b - (z - d) by ring]
  calc
    _ ≤ ∑ k, r k * ∑ j, q j * hinge z (v j + w k) := by
      apply Finset.sum_le_sum
      intro k _
      simp only [move]
      exact mul_le_mul_of_nonneg_left (hu (z - w k)) (hr k)
    _ = ∑ j, q j * ∑ k, r k * hinge z (w k + v j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [add_comm (v j), mul_left_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      simp only [add_comm (v j), move]
      exact mul_le_mul_of_nonneg_left (hw (z - v j)) (hq j)

theorem hinge_gain {b d m : ℝ} (hd : 0 ≤ d) (ha : a ≤ b) (hz : h ≤ a)
    (hm : m ≤ b - d) :
    hinge h m + hinge h a ≤ (b - h) ^ 2 + hinge h (a - d) := by
  have s : 0 ≤ a - h := sub_nonneg.mpr hz
  have u : rise h m ≤ rise h (b - d) :=
    max_le_max (sub_le_sub hm le_rfl) le_rfl
  have f : hinge h m ≤ hinge h (b - d) := pow_le_pow_left₀ (le_max_right _ _) u _
  apply le_trans (add_le_add f le_rfl)
  simp only [hinge, rise, max_eq_left s]
  rcases le_total (b - d) h with hx | hx
  · rw [max_eq_right (sub_nonpos.mpr hx)]
    nlinarith [sq_nonneg (max (a - d - h) 0), pow_le_pow_left₀ s (sub_le_sub ha le_rfl) 2]
  rw [max_eq_left (sub_nonneg.mpr hx)]
  rcases le_total (a - d) h with hy | hy
  · rw [max_eq_right (sub_nonpos.mpr hy)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hz), mul_nonneg hd (sub_nonneg.mpr ha)]
  rw [max_eq_left (sub_nonneg.mpr hy)]
  nlinarith [mul_nonneg hd (sub_nonneg.mpr ha)]

theorem centered_upper {p u : I → ℝ} {m : ℝ}
    (hpn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (hm : ∑ i, p i * u i = m) :
    avg p u (hinge h) ≤ moment p u m + hinge h m := by
  have sq (i : I) (z : ℝ) (hz : z ≤ h) : p i * hinge h (u i) ≤ p i * (u i - z) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (hpn i)
    rcases le_total (u i) h with ht | ht
    · rw [hinge, rise, max_eq_right (sub_nonpos.mpr ht), zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [hinge, rise, max_eq_left (sub_nonneg.mpr ht)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ht) (sub_le_sub_left hz _) _
  rcases le_total m h with hh | hh
  · exact (show avg p u (hinge h) ≤ moment p u m from
      Finset.sum_le_sum fun i _ => sq i m hh).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [show hinge h m = (m - h)^2 by rw [hinge, rise, max_eq_left (sub_nonneg.mpr hh)],
    ← shift hp hm]
  exact Finset.sum_le_sum fun i _ => sq i h le_rfl

theorem saved_hinge {p u : I → ℝ} {q v : J → ℝ} {m b d : ℝ}
    (hpn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (hm : ∑ i, p i * u i = m)
    (hq : ∑ i, q i = 1) (hb : ∑ i, q i * v i = b)
    (hmb : m ≤ b - d) (hv : moment p u m ≤ moment q v b)
    (hd : 0 ≤ d) (ha : a ≤ b) (hl : ∀ i, a ≤ v i)
    (ht : avg p u (hinge h) ≤ avg q v (hinge h)) :
    avg p u (hinge h) + hinge h a ≤ avg q v (hinge h) + hinge h (a - d) := by
  rcases le_total h a with hz | hz
  · have he : avg q v (hinge h) = moment q v h := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hinge, rise, max_eq_left (sub_nonneg.mpr (hz.trans (hl i)))]
    rw [he, shift hq hb]
    linarith only [centered_upper (h := h) hpn hp hm, hv, hinge_gain hd ha hz hmb]
  rw [show hinge h a = 0 by
    rw [hinge, rise, max_eq_right (sub_nonpos.mpr hz), zero_pow (by decide : 2 ≠ 0)]]
  exact add_le_add ht (sq_nonneg _)

end AkitaOriginal.MiddleTail
