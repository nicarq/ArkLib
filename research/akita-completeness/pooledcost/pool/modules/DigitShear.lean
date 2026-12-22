import Pool.PrefixPhase

namespace PooledCost.DigitShear

open PooledCost.PrefixPhase

variable {U H : Type} [Fintype U] [Fintype H]

theorem preserve (w : U → ℝ) (f : U → ℂ) (p : Equiv.Perm U)
    (hw : ∀ u, w (p u) = w u) :
    avg w (fun u => f (p u)) = avg w f := by
  apply Complex.ext
  · exact (show ∑ u, w u * (f (p u)).re = ∑ u, w u * (f u).re by
      simpa only [hw] using (Equiv.sum_comp p (fun u => w u * (f u).re)))
  · exact (show ∑ u, w u * (f (p u)).im = ∑ u, w u * (f u).im by
      simpa only [hw] using (Equiv.sum_comp p (fun u => w u * (f u).im)))

theorem switch (w : U → ℝ) (p : H → ℝ) (g : U → H → ℂ) :
    avg w (fun u => avg p (g u)) = avg p (fun i => avg w (fun u => g u i)) := by
  apply Complex.ext <;> simp only [avg, Finset.mul_sum]
  · rw [Finset.sum_comm]
    simp_rw [mul_left_comm (w _) (p _)]
  · rw [Finset.sum_comm]
    simp_rw [mul_left_comm (w _) (p _)]

theorem shifted_mean (w : U → ℝ) (p : H → ℝ) (s : H → Equiv.Perm U)
    (hp : ∑ i, p i = 1) (hw : ∀ i u, w (s i u) = w u) (f : U → ℂ) :
    avg w (fun u => avg p (fun i => f (s i u))) = avg w f := by
  rw [switch]
  simp_rw [fun i => preserve w f (s i) (hw i)]
  apply Complex.ext <;> simp only [avg, ← Finset.sum_mul, hp, one_mul]

theorem correlation (w : U → ℝ) (p : H → ℝ) (s : H → Equiv.Perm U)
    (hw : ∀ i u, w (s i u) = w u)
    (wpos : ∀ u, 0 ≤ w u) (wt : ∑ u, w u = 1)
    (hp : ∑ i, p i = 1) (f : U → ℂ) :
    power (avg w f) ≤ ∑ i, ∑ j, p i * p j *
      (∑ u, w u * paired (f (s i u)) (f (s j u))) := by
  let g := fun u => avg p (fun i => f (s i u))
  have h : power (avg w g) ≤ ∑ u, w u * power (g u) := by
    simp only [power, avg, mul_add, Finset.sum_add_distrib]
    exact add_le_add (real_average w (fun u => (g u).re) wpos wt)
      (real_average w (fun u => (g u).im) wpos wt)
  rw [show avg w g = avg w f from shifted_mean w p s hp hw f] at h
  refine h.trans_eq ?_
  simp only [g, paired_average, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (w _) (p i * p _)]

variable [AddGroup H]

theorem difference (w : U → ℝ) (p : H → ℝ) (s : H → Equiv.Perm U)
    (hw : ∀ i u, w (s i u) = w u)
    (wpos : ∀ u, 0 ≤ w u) (wt : ∑ u, w u = 1)
    (hp : ∑ i, p i = 1) (uniform : ∀ i j, p i = p j)
    (action : ∀ i j u, s (i - j) (s j u) = s i u) (f : U → ℂ) :
    power (avg w f) ≤ ∑ i, p i * (∑ u, w u * paired (f (s i u)) (f u)) := by
  let c := fun i => ∑ u, w u * paired (f (s i u)) (f u)
  have shift (i j : H) :
      ∑ u, w u * paired (f (s i u)) (f (s j u)) = c (i - j) := by
    simpa only [hw, action, c] using (Equiv.sum_comp (s j)
      (fun u => w u * paired (f (s (i-j) u)) (f u)))
  have total (j : H) : ∑ i, p i * c (i-j) = ∑ i, p i * c i := by
    have x := Equiv.sum_comp (Equiv.subRight j) (fun i => p i * c i)
    simpa only [Equiv.subRight_apply, fun i => uniform (i-j) i] using x
  refine (correlation w p s hw wpos wt hp f).trans_eq ?_
  rw [Finset.sum_comm]
  simp_rw [shift, mul_comm (p _) (p _), mul_assoc, ← Finset.mul_sum, total]
  rw [← Finset.sum_mul, hp, one_mul]

end PooledCost.DigitShear
