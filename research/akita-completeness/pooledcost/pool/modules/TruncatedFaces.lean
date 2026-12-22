import Pool.FourthAverage

namespace PooledCost.TruncatedFaces

open PrefixPhase

variable {I J : Type} [Fintype I] [Fintype J]

theorem split (w : I → ℝ) (p : J → ℝ) (a b : I → J → ℂ) (hw : ∀ i, 0 ≤ w i) :
    2 * (∑ i, w i * paired (avg p (a i)) (avg p (b i))) ≤
      (∑ i, w i * ∑ j, ∑ k, p j * p k * paired (a i j) (a i k)) +
      (∑ i, w i * ∑ j, ∑ k, p j * p k * paired (b i j) (b i k)) := by
  simp_rw [← paired_average]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  unfold power paired
  linarith only [sq_nonneg ((avg p (a i)).re - (avg p (b i)).re),
    sq_nonneg ((avg p (a i)).im - (avg p (b i)).im)]

theorem recenter (x y n e j : ℤ) (lo : -n + max (-e) 0 + 149 ≤ x)
    (hi : x < n - max e 0 - 148) (wrap : -1 ≤ j ∧ j ≤ 1)
    (raw : y = x + e + 99*j) :
    -n + 50 ≤ y ∧ y ≤ n - 50 := by
  omega

theorem combine (p inside outside risk a b cost : ℚ)
    (bound : p ≤ inside + outside + risk)
    (hit : inside ≤ cost*a) (miss : outside ≤ cost*b)
    (err : 4294967296*risk ≤ 16*(409/1000*16777216+300)) :
    p ≤ cost*(a+b) + 16*(409/1000*16777216+300)/4294967296 := by
  linarith only [bound, hit, miss, err]

theorem third (inside outside : ℚ)
    (hit : inside ≤ 97078553473440/281474976710656)
    (miss : outside ≤ 341/2048) :
    (19192/32768*(inside+outside) + 16*(409/1000*16777216+300)/4294967296) *
    (4294967296/4294967197) ≤ 325084990/10^9 := by
  linarith only [hit, miss]

end PooledCost.TruncatedFaces
