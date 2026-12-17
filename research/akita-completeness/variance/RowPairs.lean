import Mathlib

open Finset

namespace ImageVariance

theorem twoCoordinates {K : Type*} [Field K] (a b c d : K) (h : a*d-b*c ≠ 0) :
    Function.Surjective (fun z : K × K ↦ (a*z.1+b*z.2,c*z.1+d*z.2)) := by
  rintro ⟨x,y⟩
  refine ⟨((d*x-b*y)/(a*d-b*c),(a*y-c*x)/(a*d-b*c)), ?_⟩
  apply Prod.ext <;> dsimp <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring

theorem independentPivots {K L U V : Type*} (f : K → U) (g : L → V)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (fun z : K × L ↦ (f z.1,g z.2)) := by
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := hf x
  obtain ⟨v,hv⟩ := hg y
  exact ⟨(u,v),Prod.ext hu hv⟩

theorem uniformImage {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f)
    (v : H) (g : H → ℝ) :
    (Fintype.card H : ℝ) * (∑ x : G, g (f x+v)) =
    (Fintype.card G : ℝ) * ∑ y : H, g y := by
  have he (t : H) : ∑ x : G, g (f x+v) = ∑ x : G, g (f x+t) := by
    obtain ⟨u,hu⟩ := hf (v-t)
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ ?_
    intro x
    simp [map_add,hu]
    congr 1
    abel
  calc
    _ = ∑ t : H, ∑ x : G, g (f x+t) := by
      simp_rw [← he]
      simp
    _ = ∑ x : G, ∑ y : H, g y := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      exact Fintype.sum_equiv (Equiv.addLeft (f x)) _ _ (fun _ ↦ rfl)
    _ = _ := by simp

theorem independentFunctions {G H : Type*} [Fintype G] [Fintype H]
    (f : G → ℝ) (g : H → ℝ) :
    (∑ z : G × H, f z.1*g z.2) = (∑ x, f x)*(∑ y, g y) := by
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,← sum_mul]

theorem bandIndex (u d : ℕ) (hd : d < 8) :
    ((3312+8*u+d)%512)/8 = (414+u)%64 ∧ (3312+8*u+d)%512%8 = d := by
  omega

theorem uniqueOutput (u v : ℕ) (hu : u < 300) (hv : v < 300)
    (same : (414+u)%64 = (414+v)%64) (out : u%10 = v%10) : u = v := by
  omega

end ImageVariance
