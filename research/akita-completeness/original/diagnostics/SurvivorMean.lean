import EntropyLaw
open Finset
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock.Overflow

private lemma high_nonneg (y : ℤ) (hy : 0 ≤ y) :
    45227 * (((y + 136) / 256)^2 + ((-y + 136) / 256)^2) ≤ 2 * y^2 + 52918 := by
  generalize hp : (y + 136) / 256 = p
  generalize hq : (-y + 136) / 256 = q
  rcases show p = -q ∨ p = 1 - q by omega with he | he
  · rcases show p = 0 ∨ p = 1 ∨ 2 ≤ p by omega with h | h | h
    · have h' : q = 0 := by omega
      nlinarith
    · have h' : q = -1 := by omega
      have h₀ : 137 ≤ y := by omega
      nlinarith
    · have h₀ : 256 * p - 119 ≤ y := by omega
      have h₁ := mul_self_le_mul_self (by omega : 0 ≤ 256 * p - 119) h₀
      rw [show q = -p by omega]
      nlinarith only [h₁, h, sq_nonneg (p - 2)]
  · have h : 1 ≤ p := by omega
    have h₀ : 256 * p - 136 ≤ y := by omega
    have h₁ := mul_self_le_mul_self (by omega : 0 ≤ 256 * p - 136) h₀
    rw [show q = 1 - p by omega]
    nlinarith only [h₁, h, sq_nonneg (p - 1)]

private theorem high_pair (y : ℤ) :
    45227 * (((y + 136) / 256)^2 + ((-y + 136) / 256)^2) ≤ 2 * y^2 + 52918 := by
  rcases le_total 0 y with hy | hy
  · exact high_nonneg y hy
  · simpa only [neg_neg, neg_sq, add_comm] using high_nonneg (-y) (by omega)

#print axioms high_pair

private theorem high_average {ι : Type} [Fintype ι] (rev : ι ≃ ι)
    (w y : ι → ℤ) (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, w (rev i) = w i)
    (hy : ∀ i, y (rev i) = -y i) (n : ℤ)
    (hm : ∑ i, w i = 224 * n)
    (hs : ∑ i, w i * y i ^ 2 ≤ 2 * 930 * 14336 * n) :
    ∑ i, w i * (((y i + 136) / 256)^2) ≤ 721 * n := by
  have he : ∑ i, w i * (((-y i + 136) / 256)^2) =
      ∑ i, w i * (((y i + 136) / 256)^2) := by
    refine Fintype.sum_equiv rev _ _ ?_
    intro i
    rw [hr, hy]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    show 45227 * (w i * (((y i + 136) / 256)^2) + w i * (((-y i + 136) / 256)^2)) ≤
        2 * (w i * y i ^ 2) + 52918 * w i by
      linarith only [mul_le_mul_of_nonneg_left (high_pair (y i)) (hw i)])
  simp only [sum_add_distrib, ← mul_sum, he, hm] at h
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hw i)
  linarith only [hn, hm, hs, h]

#print axioms high_average

private theorem edge_gap (x y a b u : ℚ) (hx : x ≤ 22186 + a) (hy : y ≤ 22186 + b)
    (hu : 58302 - x - y < u) : 13930 - u < a + b := by
  linarith

private theorem covered_gap (x y a b : ℚ) (hx : x ≤ 22186 + a) (hy : y ≤ 22186 + b)
    (ha : a ≤ 6400) (hb : b ≤ 6400) : 1130 ≤ 58302 - x - y := by
  linarith

private theorem necessary_movement {ι : Type} [Fintype ι] (u : ι → ℚ) (g t : ℚ)
    (ht : 0 < t) (hg : t ≤ g)
    (hs : g < g / 2 + ∑ i, min |u i| (129 * (u i)^2 / g)) :
    t / 2 < ∑ i, min |u i| (129 * (u i)^2 / t) ∧
    t^2 < 258 * ∑ i, (u i)^2 := by
  have hf : t / 2 < ∑ i, min |u i| (129 * (u i)^2 / t) := by
    have h₁ : t / 2 < ∑ i, min |u i| (129 * (u i)^2 / g) := by linarith
    refine lt_of_lt_of_le h₁ (sum_le_sum ?_)
    intro i _
    exact min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) ht hg)
  refine ⟨hf, ?_⟩
  have h₂ := lt_of_lt_of_le hf (Finset.sum_le_sum (s := univ)
    (fun i _ ↦ min_le_right |u i| (129 * (u i)^2 / t)))
  rw [← Finset.sum_div, ← Finset.mul_sum] at h₂
  linarith only [(lt_div_iff₀ ht).mp h₂]

#print axioms necessary_movement

private theorem residual_charge (k bad good : ℚ) (h : k ≤ good + (512 * 511) * bad)
    (hb : bad ≤ 1 / 2^167) (hg : good ≤ 4054 / 2^150) :
    k ≤ 4056 / 2^150 := by
  linarith

#print axioms edge_gap
#print axioms covered_gap
#print axioms residual_charge

end AkitaOriginal.Stock.Overflow
