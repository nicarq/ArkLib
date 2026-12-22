import Pool.DigitShear

namespace PooledCost.OpenCross

open PooledCost.PrefixPhase Finset

variable {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H]

def diff (f g : ℂ) : ℂ := ⟨paired f g, f.im*g.re-f.re*g.im⟩

theorem positive (z : ℂ) : 0 ≤ power z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem unpair (z : ℂ) : z.re ^ 2 ≤ power z :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem double (p : Y → ℝ) (g : Y → Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1) :
    (∑ y, ∑ z, p y * p z * g y z) ^ 2 ≤
    ∑ y, ∑ z, p y * p z * (g y z) ^ 2 := by
  simp only [mul_assoc, ← mul_sum]
  refine (real_average p _ hp sp).trans ?_
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (real_average p (g y) hp sp) (hp y)

theorem fourth (w : X → ℝ) (p : Y → ℝ) (f : X → Y → ℂ)
    (hw : ∀ x, 0 ≤ w x) (sw : ∑ x, w x = 1)
    (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1) :
    power (avg w fun x => avg p (f x)) ^ 2 ≤
      ∑ y, ∑ z, p y * p z * power (avg w fun x => diff (f x y) (f x z)) := by
  let g := fun x => avg p (f x)
  have a : power (avg w g) ≤ ∑ x, w x * power (g x) := by
    simp only [power, avg, mul_add, sum_add_distrib]
    exact add_le_add (real_average w (fun x => (g x).re) hw sw)
      (real_average w (fun x => (g x).im) hw sw)
  let v := fun y z => avg w fun x => diff (f x y) (f x z)
  have b : (∑ x, w x * power (g x)) = ∑ y, ∑ z, p y * p z * (v y z).re := by
    simp only [g, paired_average, mul_sum]
    simp only [v, avg, diff, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    simp_rw [mul_left_comm (w _) (p y * p _)]
  refine (pow_le_pow_left₀ (positive _) (a.trans_eq b) 2).trans ?_
  refine (double p (fun y z => (v y z).re) hp sp).trans ?_
  exact sum_le_sum fun y _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (unpair (v y z)) (mul_nonneg (hp _) (hp _))

variable [AddGroup H]

theorem shifted (w : X → ℝ) (u : H → ℝ) (s : H → Equiv.Perm X) (f : X → ℂ)
    (hw : ∀ x, 0 ≤ w x) (sw : ∑ x, w x = 1)
    (hu : ∀ h, 0 ≤ u h) (su : ∑ h, u h = 1) (uniform : ∀ i j, u i = u j)
    (preserve : ∀ i x, w (s i x) = w x)
    (action : ∀ i j x, s (i - j) (s j x) = s i x) :
    power (avg w f) ^ 2 ≤
      ∑ i, u i * power (avg w fun x => diff (f (s i x)) (f x)) := by
  let v := fun i => avg w fun x => diff (f (s i x)) (f x)
  have a : power (avg w f) ≤ ∑ i, u i * (v i).re :=
    DigitShear.difference w u s preserve hw sw su uniform action f
  refine (pow_le_pow_left₀ (positive _) a 2).trans ?_
  refine (real_average u (fun i => (v i).re) hu su).trans ?_
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (unpair _) (hu _)

theorem eighth (w : X → ℝ) (p : Y → ℝ) (u : H → ℝ) (s : H → Equiv.Perm X)
    (f : X → Y → ℂ)
    (hw : ∀ x, 0 ≤ w x) (sw : ∑ x, w x = 1)
    (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1)
    (hu : ∀ h, 0 ≤ u h) (su : ∑ h, u h = 1) (uniform : ∀ i j, u i = u j)
    (preserve : ∀ i x, w (s i x) = w x)
    (action : ∀ i j x, s (i - j) (s j x) = s i x) :
    power (avg w fun x => avg p (f x)) ^ 4 ≤ ∑ y, ∑ z, p y * p z *
      ∑ i, u i * power (avg w fun x => diff
        (diff (f (s i x) y) (f (s i x) z)) (diff (f x y) (f x z))) := by
  let v := fun y z x => diff (f x y) (f x z)
  rw [show (4:ℕ)=2*2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (fourth w p f hw sw hp sp) 2).trans ?_
  refine (double p (fun y z => power (avg w (v y z))) hp sp).trans ?_
  exact sum_le_sum fun y _ => sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (shifted w u s (v y z) hw sw hu su uniform preserve action) (mul_nonneg (hp _) (hp _))

end PooledCost.OpenCross
