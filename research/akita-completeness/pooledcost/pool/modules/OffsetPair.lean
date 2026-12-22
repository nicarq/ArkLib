import Pool.TensorMoment

namespace PooledCost.OffsetPair

open PrefixPhase TensorMoment Finset

variable {U H M : Type} [Fintype U] [Fintype H] [Fintype M]

theorem weighted (c g : H → ℂ) (L : ℝ) (cost : ∑ h, ‖c h‖ ≤ L) :
    ‖∑ h, c h * g h‖ ^ 2 ≤ L * ∑ h, ‖c h‖ * ‖g h‖ ^ 2 := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun h => Real.sqrt ‖c h‖)
    (fun h => Real.sqrt ‖c h‖ * ‖g h‖)
  have hs (h : H) : Real.sqrt ‖c h‖ ^ 2 = ‖c h‖ := Real.sq_sqrt (norm_nonneg _)
  simp_rw [mul_pow, ← mul_assoc, ← sq, hs] at cs
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  exact cs.trans (mul_le_mul_of_nonneg_right cost
    (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))

theorem common (w : U → ℝ) (p : M → ℝ) (c : U → H → ℂ) (g : U → H → M → ℂ)
    (d : U → M → M → ℝ) (L : ℝ) (hp : ∀ m, 0 ≤ p m) (hw : ∀ u, 0 ≤ w u)
    (total : ∑ u, w u = 1) (hL : 0 ≤ L) (cost : ∀ u, ∑ h, ‖c u h‖ ≤ L)
    (hd : ∀ u m n, 0 ≤ d u m n)
    (test : ∀ h m n,
      ∑ u, w u * (‖c u h‖ * paired (g u h m) (g u h n)) ≤
      ∑ u, w u * (‖c u h‖ * d u m n)) :
    ‖TensorMoment.mean w (fun u => ∑ h, c u h * avg p (g u h))‖ ^ 2 ≤
      L^2 * ∑ u, w u * ∑ m, ∑ n, p m * p n * d u m n := by
  have initial := jensen 2 (by decide) w (fun _ => 1)
    (fun u => ∑ h, c u h * avg p (g u h)) hw total (fun _ => by simp)
  simp only [one_mul] at initial
  have normpower (z : ℂ) : ‖z‖^2 = power z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [power, sq]
  have each (u : U) := weighted (c u) (fun h => avg p (g u h)) L (cost u)
  have sumtest (h : H) (m n : M) :
      ∑ u, w u * (‖c u h‖ * (p m * p n * paired (g u h m) (g u h n))) ≤
      ∑ u, w u * (‖c u h‖ * (p m * p n * d u m n)) := by
    have a := mul_le_mul_of_nonneg_left (test h m n) (mul_nonneg (hp m) (hp n))
    simp only [mul_sum] at a
    simp_rw [mul_left_comm (p m * p n) (w _), mul_left_comm (p m * p n) ‖c _ _‖] at a
    exact a
  have move (h : H) :
      ∑ u, w u * (‖c u h‖ * ‖avg p (g u h)‖^2) ≤
      ∑ u, w u * (‖c u h‖ * ∑ m, ∑ n, p m * p n * d u m n) := by
    simp_rw [normpower, paired_average, mul_sum]
    rw [sum_comm, sum_comm (s := (univ : Finset U))]
    refine sum_le_sum fun m _ => ?_
    rw [sum_comm, sum_comm (s := (univ : Finset U))]
    exact sum_le_sum fun n _ => sumtest h m n
  refine initial.trans ((sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (each u) (hw u)).trans ?_)
  simp_rw [mul_left_comm (w _) L, ← mul_sum]
  rw [sq L, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  simp_rw [mul_sum (s := (univ : Finset H))]
  rw [sum_comm]
  refine (sum_le_sum fun h _ => move h).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [← mul_sum, ← sum_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (cost u) (mul_nonneg (hw u)
    (sum_nonneg fun m _ => sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (hp m) (hp n)) (hd u m n)))

end PooledCost.OffsetPair
