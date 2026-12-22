import Pool.ResponseCap
import Pool.IndicatorAverage
import Mathlib.Tactic.Ring

namespace PooledCost.ProposalSeries

variable {m n : ℕ}

def series (x : ℚ) : List ℚ → ℚ → ℚ → ℚ
  | [], _, _ => 0
  | a :: c, s, t => a * t + series x c t (2 * x * t - s)

def sampled (w : Raw n) (f : Fin n → ℚ) : List ℚ → ℚ → ℚ → ℚ
  | [], _, _ => 0
  | a :: c, s, t =>
      a * t + mean w (fun i => sampled w f c t (2 * f i * t - s))

theorem linear (x : ℚ) (c : List ℚ) :
    ∃ p q : ℚ, ∀ s t, series x c s t = p * s + q * t := by
  induction c with
  | nil => exact ⟨0, 0, fun s t => by simp [series]⟩
  | cons a c ih =>
    obtain ⟨p, q, h⟩ := ih
    exact ⟨-q, a + p + 2 * x * q, fun s t => by rw [series, h]; ring⟩

theorem sampled_mean (w : Raw n) (f : Fin n → ℚ) (c : List ℚ) (s t : ℚ) :
    sampled w f c s t = series (mean w f) c s t := by
  induction c generalizing s t with
  | nil => rfl
  | cons a c ih =>
    obtain ⟨p, q, h⟩ := linear (mean w f) c
    simp only [sampled, series, ih, h]
    have hx : ∀ i, p * t + q * (2 * f i * t - s) = (p * t - q * s) + (2 * q * t) * f i :=
      fun _ => by ring
    simp only [hx, Independent.mean_add, Independent.mean_const, Independent.mean_scale]
    ring

def polynomial (a : ℚ) (c : List ℚ) (x : ℚ) := a + series x c 1 x

def score (w : Raw n) (f : Fin n → ℚ) (a : ℚ) (c : List ℚ) : ℚ :=
  a + mean w (fun i => sampled w f c 1 (f i))

theorem score_mean (w : Raw n) (f : Fin n → ℚ) (a : ℚ) (c : List ℚ) :
    score w f a c = polynomial a c (mean w f) := by
  obtain ⟨p, q, h⟩ := linear (mean w f) c
  simp only [score, polynomial, sampled_mean, h, Independent.mean_add, Independent.mean_const,
    Independent.mean_scale]

def estimate (h : Prefix n) (cap a : ℚ) (c : List ℚ) : ℚ :=
  gamma / gap * multiplier h.xD *
    score h.raw (fun i => (2 / cap) * proposal h i + (-1)) a c

theorem comparison (h : Prefix n) (cap a : ℚ) (c : List ℚ) (e : ℚ)
    (hc : max (scale - allowance h) 0 ≤ cap)
    (lower : ∀ y, 0 ≤ y → y ≤ cap →
      max (y - credit h) 0 ≤ polynomial a c ((2 / cap) * y + (-1)))
    (upper : ∀ y, 0 ≤ y → y ≤ cap →
      gamma / gap * multiplier h.xD *
      (polynomial a c ((2 / cap) * y + (-1)) - max (y - credit h) 0) ≤ e) :
    response h ≤ estimate h cap a c ∧ estimate h cap a c ≤ response h + e := by
  have hu := (Absolute.mean_cap h).trans hc
  have hl : 0 ≤ mean h.raw (proposal h) := by
    apply Finset.sum_nonneg
    intro i _
    rw [RawCost.identity]
    exact mul_nonneg (h.raw.nonneg i) (le_max_right _ _)
  simp only [estimate, response, score_mean, Independent.mean_add, Independent.mean_scale,
    Independent.mean_const]
  exact ⟨mul_le_mul_of_nonneg_left (lower _ hl hu) (RawCost.factor_nonneg h.xD),
    by linarith only [upper _ hl hu]⟩

theorem integrate (d : Reached m n) (Q : Fin m → ℚ) (e : ℚ) (he : 0 ≤ e)
    (bound : ∀ j, response (d.history j) ≤ Q j ∧ Q j ≤ response (d.history j) + e) :
    expected d ≤ ∑ j, d.mass j * Q j ∧ (∑ j, d.mass j * Q j) ≤ expected d + e := by
  refine ⟨Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (bound j).1 (d.nonneg j), ?_⟩
  calc
    _ ≤ ∑ j, d.mass j * (response (d.history j) + e) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound j).2 (d.nonneg j)
    _ = expected d + (∑ j, d.mass j) * e := by
      simp only [expected, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left he d.total)

end PooledCost.ProposalSeries
