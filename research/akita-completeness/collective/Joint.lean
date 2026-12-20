import Trial

open Finset

namespace AkitaCollective

theorem reprice {ι : Type*} [Fintype ι] (old new : ι → ℝ) (m d z : ℝ)
    (bill : ∑ i, old i ≤ m+d+z) :
    ∑ i, new i ≤ m+d+(z + ∑ i, (new i-old i)) := by
  rw [sum_sub_distrib]
  linarith

theorem ratioLine (q a b m l v : ℝ) (hm : 0 < m)
    (line : q*m ≤ v*(a*m+b*l)) :
    q ≤ a*v+b*v/m*l := by
  apply le_of_mul_le_mul_right _ hm
  field_simp
  linarith only [line]

theorem knownAndRemaining {ι : Type*} [Fintype ι]
    (k a b m w y u l z : ℝ) (weight d : ι → ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hu : 0 ≤ u)
    (gap : 0 < k-a*m) (hc : 0 ≤ b*k/(a*(k-a*m)))
    (cap : b*k/(a*(k-a*m)) ≤ 13/2000)
    (base : b*k/(a*(k-a*m))/5 ≤ b*m/(k-a*m))
    (hw : ∀ i, 0 < weight i) (hl : 0 < l) (hs : l + ∑ i, weight i = 1)
    (bill : w ≤ m + (∑ i, d i) + z) (line : (k-a*w)*y ≤ b*w+u) :
    y ≤ (∑ i, weight i * cost (b*m/(k-a*m)) (b*k/(a*(k-a*m)))
      (a*d i/(k-a*m)/weight i)) +
      min 1 (l * cost (b*m/(k-a*m)) (b*k/(a*(k-a*m))) (a*z/(k-a*m)/l)) +
      5*(u/(k-a*m)) := by
  let v : Option ι → ℝ := fun i => Option.elim i l weight
  let e : Option ι → ℝ := fun i => Option.elim i z d
  have hv : ∀ i, 0 < v i := by
    rintro (_|i)
    · exact hl
    · exact hw i
  have sumv : ∑ i, v i = 1 := by rw [Fintype.sum_option]; exact hs
  have sume : w ≤ m + ∑ i, e i := by
    rw [Fintype.sum_option]
    change w ≤ m + (z+∑ i, d i)
    linarith only [bill]
  have h := collective k a b m w y u v e ha hb hy hy1 hu gap hc cap base hv sumv sume line
  rw [Fintype.sum_option, add_comm (v none * _)] at h
  rcases le_total (l * cost (b*m/(k-a*m)) (b*k/(a*(k-a*m))) (a*z/(k-a*m)/l)) 1 with lo|hi
  · rw [min_eq_right lo]
    exact h
  · rw [min_eq_left hi, add_comm _ (1:ℝ)]
    exact hy1.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sum_nonneg
      (fun i _ => mul_nonneg (hw i).le (nonneg _ _ _ hc base)))) (by positivity))

end AkitaCollective
