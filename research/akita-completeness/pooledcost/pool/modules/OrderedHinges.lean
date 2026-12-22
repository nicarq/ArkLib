import Pool.CoupledBills

namespace PooledCost.OrderedHinges

variable {n m : ℕ}

def dominates (w : Raw n) (v : Raw m) (x : Fin n → ℚ) (u : Fin m → ℚ) : Prop :=
  ∀ s : ℚ, mean w (fun i => max (x i - s) 0) ≤ mean v (fun j => max (u j - s) 0)

theorem threshold (u z : Fin m → ℚ) (hu : Antitone u) (hz : Antitone z)
    (hm : 0 < m) (c : ℚ) :
    ∃ t, ∀ j, (u j ≤ t ∧ z j ≤ c-t) ∨ (t ≤ u j ∧ c-t ≤ z j) := by
  let f (j : Fin m) := min (u j) (c-z j)
  have h : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ f h
  refine ⟨f k, fun j => ?_⟩
  have lo : min (u j) (c-z j) ≤ f k := hk j (Finset.mem_univ _)
  have hi : f k ≤ max (u j) (c-z j) := by
    rcases le_total j k with h | h
    · exact (min_le_left _ _).trans ((hu h).trans (le_max_left _ _))
    · exact (min_le_right _ _).trans ((sub_le_sub_left (hz h) _).trans (le_max_right _ _))
  rcases le_total (u j) (c-z j) with h | h
  · rw [min_eq_left h] at lo
    rw [max_eq_right h] at hi
    exact Or.inl ⟨lo, by linarith only [hi]⟩
  · rw [min_eq_right h] at lo
    rw [max_eq_left h] at hi
    exact Or.inr ⟨hi, by linarith only [lo]⟩

theorem add (w : Raw n) (v : Raw m) (x y : Fin n → ℚ) (u z : Fin m → ℚ)
    (hm : 0 < m) (hu : Antitone u) (hz : Antitone z)
    (hx : dominates w v x u) (hy : dominates w v y z) :
    dominates w v (fun i => x i + y i) (fun j => u j + z j) := by
  intro c
  obtain ⟨t,ht⟩ := threshold u z hu hz hm c
  have main := DigitLaw.comonotone_hinge w v x y u z t (c-t) (hx t) (hy (c-t)) ht
  rw [show t + (c-t) = c by ring] at main
  exact main

theorem total {A : Type} (w : Raw n) (v : Raw m) (x : A → Fin n → ℚ)
    (u : A → Fin m → ℚ) (hm : 0 < m) (hu : ∀ a, Antitone (u a))
    (hx : ∀ a, dominates w v (x a) (u a)) (s : Finset A) :
    dominates w v (fun i => ∑ a ∈ s, x a i) (fun j => ∑ a ∈ s, u a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro t
    simp only [Finset.sum_empty, Independent.mean_const, le_refl]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    apply add w v _ _ _ _ hm (hu a) _ (hx a) ih
    intro j k hjk
    exact Finset.sum_le_sum fun b _ => hu b hjk

theorem sufficient (joint x y : ℚ)
    (bound : joint ≤ 2306/10^9 + 200/199 * (1/65536 + x + y))
    (image : 10^9*y ≤ 551682) (response : 10^9*x ≤ 3410764) :
    joint ≤ 1/250 := by
  linarith only [bound, image, response]

end PooledCost.OrderedHinges
