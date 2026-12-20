import Frequency

namespace AkitaPairs

theorem narrow (r c n p t d : ℕ)
    (classes : (n = 2 ∧ p = 0) ∨ (n = 4 ∧ p = 1) ∨ (n = 9 ∧ p = 2))
    (rangeT : d ≤ t ∧ t ≤ d+2 ∧ t ≤ 2*d)
    (entropy : 32*r ≤ 128+3*(249*t+(n-(t-d))*(c+t)))
    (whole : 56*d ≤ r+t) (high : 24*max (max 1 d) (p+(t-d)) ≤ r-c)
    (mixed : 32*max (max 1 d) (p+(t-d)) ≤ r-c ∨ 32*d ≤ c+t) :
    n = 9 ∧ ((d = 3 ∧ t = 4) ∨ (d = 4 ∧ t = 6)) := by
  have h : t-d = 0 ∨ t-d = 1 ∨ t-d = 2 := by omega
  rcases classes with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rcases h with h|h|h <;> rw [h] at entropy <;> norm_num at entropy <;> omega

theorem fourImages (r n p d x y a b : ℕ)
    (classes : (n = 2 ∧ p = 0) ∨ (n = 4 ∧ p = 1) ∨ (n = 9 ∧ p = 2))
    (left : 16*r ≤ 64+3*(249*x+(n-x)*(a+x)))
    (right : 16*r ≤ 64+3*(249*y+(n-y)*(b+y)))
    (order : x ≤ y) (hy : y ≤ d) (ht : d ≤ x+y ∧ x+y ≤ d+2) :
    r+(x+y) < 56*d ∨ r-(a+b) < 24*max (max 1 d) (p+(x+y-d)) ∨
    (r-(a+b) < 32*max (max 1 d) (p+(x+y-d)) ∧ a+b+(x+y) < 32*d) ∨
    (n = 9 ∧ r-(a+b) < 24*(3+(x+y-d)) ∧
      2*747+7*3*50+51 < 16*r ∧ 3*747+6*3*(b+1)+51 < 16*r) := by
  have sum := ImageFrequency.addRanks r n d x y a b left right ⟨order.trans hy,hy⟩
  refine or_iff_not_imp_left.mpr (fun h1 => or_iff_not_imp_left.mpr (fun h2 =>
    or_iff_not_imp_left.mpr (fun h3 => ?_)))
  obtain ⟨rfl,h⟩ := narrow r (a+b) n p (x+y) d classes ⟨ht.1,ht.2,by omega⟩
    sum (le_of_not_gt h1) (le_of_not_gt h2) (by omega)
  have cases : (d = 3 ∧ x = 1 ∧ y = 3) ∨ (d = 3 ∧ x = 2 ∧ y = 2) ∨
      (d = 4 ∧ x = 2 ∧ y = 4) ∨ (d = 4 ∧ x = 3 ∧ y = 3) := by omega
  rcases cases with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
    norm_num at left right h1 h2 h3 ⊢ <;> omega

theorem preserveFourth (m kept k r : ℕ) (hm : 4 ≤ m)
    (spent : (m-kept)*k ≤ r) (room : r < (m-3)*k) : 4 ≤ kept := by
  by_contra! h
  have := Nat.mul_le_mul_right k (show m-3 ≤ m-kept by omega)
  omega

theorem twoSigns (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (small : x+y < 3) :
    x = 1 ∧ y = 1 := by omega

theorem anchor {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (quot : V →ₗ[K] W) (a v : V) (prefixSpace : Submodule K V)
    (contained : LinearMap.ker quot ≤ prefixSpace)
    (live : quot a ≠ 0) (dim : Module.finrank K (Submodule.span K {quot a,quot v}) = 1) :
    ∃ c : K, v - c • a ∈ prefixSpace := by
  let S := Submodule.span K ({quot a,quot v} : Set W)
  let x : S := ⟨quot a, Submodule.subset_span (by simp)⟩
  let y : S := ⟨quot v, Submodule.subset_span (by simp)⟩
  have nx : x ≠ 0 := fun h => live (congrArg Subtype.val h)
  obtain ⟨c,h⟩ := (finrank_eq_one_iff_of_ne_zero' x nx).mp dim y
  refine ⟨c,contained ?_⟩
  rw [LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero]
  exact congrArg Subtype.val h.symm

theorem localPairs {ι J : Type*} [Fintype J] (s : Finset ι) (p : ι → ℝ)
    (H : ι → Prop) (A : J → ι → Prop) [DecidablePred H] [∀ j, DecidablePred (A j)]
    (u : ℝ) (pos : ∀ i ∈ s, 0 ≤ p i) (cover : ∀ i ∈ s, H i → ∃ j, A j i)
    (each : ∀ j, ∑ i ∈ s, (if A j i then p i else 0) ≤ u) :
    ∑ i ∈ s, (if H i then p i else 0) ≤ Fintype.card J * u := by
  open Finset in
    calc
      _ ≤ ∑ i ∈ s, ∑ j, (if A j i then p i else 0) := by
        refine sum_le_sum (fun i hi => ?_)
        have hpos : ∀ j ∈ (univ : Finset J), 0 ≤ if A j i then p i else 0 := by
          intro j _
          split <;> simp [pos i hi]
        split
        · next h =>
          obtain ⟨j,hj⟩ := cover i hi h
          simpa only [ite_eq_left hj] using single_le_sum hpos (mem_univ j)
        · exact sum_nonneg hpos
      _ ≤ _ := by
        rw [sum_comm]
        simpa using sum_le_sum (s := univ) (fun j _ => each j)

end AkitaPairs
