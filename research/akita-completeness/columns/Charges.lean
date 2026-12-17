import Mathlib.Combinatorics.SetFamily.LYM
import Residual

open Finset AkitaExterior

namespace AkitaColumns

theorem tieFamily {ι : Type*} [Fintype ι] (w : ι → ℝ) (b t : ℝ) (ht : 0 ≤ t)
    (heavy : ∀ i, t < w i) (family : Finset (Finset ι))
    (small : ∀ s ∈ family, -t ≤ b + 2 * ∑ i ∈ s, w i ∧ b + 2 * ∑ i ∈ s, w i ≤ t) :
    family.card ≤ (Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  apply IsAntichain.sperner
  intro s hs r hr ne sub
  obtain ⟨i, hi, hni⟩ := exists_of_ssubset (s₁ := s) (s₂ := r)
    ⟨sub, fun h => ne (Subset.antisymm sub h)⟩
  have he : w i ≤ ∑ j ∈ r \ s, w j :=
    single_le_sum (fun j _ => ht.trans (heavy j).le) (mem_sdiff.mpr ⟨hi,hni⟩)
  have eq := sum_sdiff sub (f := w)
  linarith [(small s hs).1, (small r hr).2, heavy i]

theorem crossing (pos neg center bound : ℝ)
    (symm : pos + neg = 1 + center) (same : pos = neg) (small : center ≤ bound) :
    pos ≤ (1+bound)/2 := by linarith

theorem heavyCount (n k a t v : ℝ) (gap : 0 < a^2-t^2)
    (cover : v ≤ k*a^2+(n-k)*t^2) : (v-n*t^2)/(a^2-t^2) ≤ k := by
  rw [div_le_iff₀ gap]
  linarith

theorem flatten (x y z u p q : ℝ) (delta : 0 ≤ x-y-z+u) :
    let value := fun r s => (1-r)*(1-s)*x+r*(1-s)*y+(1-r)*s*z+r*s*u
    (value p q + value q p)/2 ≤ value ((p+q)/2) ((p+q)/2) := by
  dsimp
  nlinarith only [mul_nonneg (sq_nonneg (p-q)) delta]

theorem tangentCost (b a s x : ℝ) (hb : 0 < b) (hs : 0 ≤ s) :
    s*x-(s-a)^2/(4*b) ≤ penalty b (a/(2*b)) x := by
  let t := max 0 (x+a/(2*b))
  have h := mul_le_mul_of_nonneg_left (le_max_right 0 (x+a/(2*b))) hs
  change s*(x+a/(2*b)) ≤ s*t at h
  calc
    _ ≤ s*t - s*(a/(2*b)) - (s-a)^2/(4*b) := by linarith
    _ ≤ b*(t^2-(a/(2*b))^2) := by
      field_simp
      nlinarith [sq_nonneg (2*b*t-s)]

theorem retainedCost (beta l x : ℝ) (hb : 0 < beta) :
    l*x-l^2/(4*beta) ≤ beta*x^2 := by
  field_simp
  nlinarith [sq_nonneg (2*beta*x-l)]

theorem column (n : ℕ) (d : Fin n → ℝ) (b a beta l s cap y r cost fixed : ℝ)
    (hb : 0 < b) (hbeta : 0 < beta) (hs : 0 ≤ s) (hl : s ≤ l)
    (hc : ∑ i, d i ≤ cap) (hr : r ≤ y + ∑ i, d i)
    (price : cost ≤ fixed + l*r - (l-s)*cap - (n:ℝ)*((s-a)^2/(4*b)) - l^2/(4*beta)) :
    cost ≤ fixed + beta*y^2 + ∑ i, penalty b (a/(2*b)) (d i) := by
  have hp := sum_le_sum (s := univ) (fun i _ => tangentCost b a s (d i) hb hs)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
  have h1 := mul_le_mul_of_nonneg_left hr (hs.trans hl)
  have h2 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hl)
  linarith only [price, hp, h1, h2, retainedCost beta l y hbeta]

end AkitaColumns
