import Pool.OrderedHinges

namespace PooledCost.ScaledProfiles

open Finset

variable {m n : ℕ}

theorem thresholds (v : Raw m) (u z : Fin m → ℚ) (hu : Antitone u) (hz : Antitone z)
    (up : ∀ j, 0 ≤ u j) (zp : ∀ j, 0 ≤ z j) (c : ℚ) (hc : 0 ≤ c) :
    ∃ s t : ℚ, 0 ≤ s ∧ 0 ≤ t ∧ c = s + t ∧
      ∀ j, (u j ≤ s ∧ z j ≤ t) ∨ (s ≤ u j ∧ t ≤ z j) := by
  have hm : 0 < m := by
    by_contra h
    have h0 := Nat.eq_zero_of_not_pos h
    subst m
    have h1 := v.total
    simp at h1
  obtain ⟨a, common⟩ := OrderedHinges.threshold u z hu hz hm c
  by_cases left : a < 0
  · refine ⟨0,c,le_rfl,hc,by ring,fun j => Or.inr ⟨up j, ?_⟩⟩
    rcases common j with h | h
    · exact (left.not_ge ((up j).trans h.1)).elim
    · linarith only [left, h.2]
  by_cases right : c < a
  · refine ⟨c,0,hc,le_rfl,by ring,fun j => Or.inr ⟨?_,zp j⟩⟩
    rcases common j with h | h
    · linarith only [right, h.2, zp j]
    · linarith only [right, h.1]
  exact ⟨a,c-a,le_of_not_gt left,sub_nonneg.mpr (le_of_not_gt right),by ring,common⟩

def compares (w : Raw n) (v : Raw m) (d : ℚ) (x : Fin n → ℚ) (y : Fin m → ℚ) : Prop :=
  ∀ t : ℚ, 0 ≤ t →
    mean w (fun i => max (x i - t) 0) ≤ d * mean v (fun j => max (y j - t) 0)

theorem pair (w : Raw n) (v : Raw m) (d : ℚ) (x y : Fin n → ℚ) (u z : Fin m → ℚ)
    (hu : Antitone u) (hz : Antitone z) (up : ∀ j, 0 ≤ u j) (zp : ∀ j, 0 ≤ z j)
    (hx : compares w v d x u) (hy : compares w v d y z) :
    compares w v d (fun i => x i + y i) (fun j => u j + z j) := by
  intro c hc
  obtain ⟨s,t,hs,ht,rfl,common⟩ := thresholds v u z hu hz up zp c hc
  refine (DigitLaw.sum_hinge w x y s t).trans ((add_le_add (hx s hs) (hy t ht)).trans ?_)
  rw [← mul_add, ← Independent.mean_add]
  apply le_of_eq
  congr 1
  apply congrArg (mean v)
  funext j
  rcases common j with ⟨a,b⟩ | ⟨a,b⟩
  · rw [max_eq_right (sub_nonpos.mpr a), max_eq_right (sub_nonpos.mpr b),
      max_eq_right (sub_nonpos.mpr (add_le_add a b)), add_zero]
  · rw [max_eq_left (sub_nonneg.mpr a), max_eq_left (sub_nonneg.mpr b),
      max_eq_left (sub_nonneg.mpr (add_le_add a b)), add_sub_add_comm]

theorem combine {ι : Type} (A : Finset ι) (w : Raw n) (v : Raw m) (d : ℚ)
    (x : ι → Fin n → ℚ) (u : ι → Fin m → ℚ) (ordered : ∀ a, Antitone (u a))
    (pos : ∀ a j, 0 ≤ u a j) (one : ∀ a, compares w v d (x a) (u a)) :
    compares w v d (fun i => ∑ a ∈ A, x a i) (fun j => ∑ a ∈ A, u a j) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro t ht
    simp [mean, max_eq_right (neg_nonpos.mpr ht)]
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    apply pair w v d (x a) _ (u a) _ (ordered a) _ (pos a) _ (one a) ih
    · exact fun _ _ h => sum_le_sum fun b _ => ordered b h
    · exact fun _ => sum_nonneg fun b _ => pos b _

theorem allowance (p x y bad : ℚ)
    (paid : p ≤ 2307 / 10^9 + 200 / 199 * (1 / 65536 + x + y))
    (response : x ≤ 1988606 / 10^9)
    (images : y ≤ 1435524 / 10^9 + bad) :
    p ≤ 3458980 / 10^9 + 200 / 199 * bad ∧
    (bad ≤ 538314 / 10^9 → p ≤ 1 / 250) := by
  constructor
  · linarith
  · intro h
    linarith

end PooledCost.ScaledProfiles
