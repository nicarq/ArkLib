import Pool.PairedPrefix
import Pool.ExhaustionMass

namespace PooledCost.FourOffsets

variable {U T B : Type} [AddCommGroup U] [AddCommGroup T] [AddCommGroup B] {n : ℕ}

theorem assemble (observe : U →+ T) (image : U →+ (Fin n → B))
    (move : ∀ (i : Fin n) (b : B), ∃ v, observe v = 0 ∧ image v i = b ∧
      ∀ j < i, image v j = 0) (target : Fin n → B) :
    ∃ v, image v = target ∧ observe v = 0 := by
  have step (k : ℕ) (hk : k ≤ n) :
      ∃ v, observe v = 0 ∧ ∀ i : Fin n, i.val < k → image v i = target i := by
    induction k with
    | zero => exact ⟨0, map_zero observe, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu, earlier⟩ := ih (by omega)
      let i : Fin n := ⟨k, hk⟩
      obtain ⟨v, hv, at_i, before⟩ := move i (target i - image u i)
      refine ⟨v + u, by rw [map_add, hv, hu, add_zero], ?_⟩
      intro j hj
      rw [map_add, Pi.add_apply]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
      · rw [before j (show j < i from h), zero_add, earlier j h]
      · have same : j = i := Fin.ext h
        rw [same, at_i, sub_add_cancel]
  obtain ⟨v, hv, done⟩ := step n le_rfl
  exact ⟨v, funext fun i => done i i.isLt, hv⟩

theorem distribution [Fintype U] [Fintype B]
    (observe : U →+ T) (image : U →+ (Fin n → B))
    (move : ∀ (i : Fin n) (b : B), ∃ v, observe v = 0 ∧ image v i = b ∧
      ∀ j < i, image v j = 0) (w : T → ℝ) (cost : (Fin n → B) → ℝ) :
    (Fintype.card (Fin n → B) : ℝ) * ∑ u, w (observe u) * cost (image u) =
       (∑ u, w (observe u)) * ∑ z, cost z := by
  exact PairedPrefix.uniform image observe observe
    (fun z => by
      obtain ⟨v, hi, ho⟩ := assemble observe image move z
      exact ⟨v, hi, ho, ho⟩) (fun t _ => w t) cost

theorem addresses (j z k : ℕ) (hj : j < 640) (hz : 256 ≤ z)
    (hi : z < 1408) (later : (j / 64 + 1) * 64 ≤ z)
    (digit : j % 11 = z % 11) (hk : k < 8) :
    j / 64 < z / 64 ∧ 220 ≤ z ∧
    (8*j+k)/88 = j/11 ∧ (8*z+k)/88 = z/11 ∧
    (8*j+k)%88 = (8*z+k)%88 ∧ (8*j+k)%11 = (8*z+k)%11 ∧
    (8*z+k)/88 < 128 ∧ (8*z+k)/11 < 1024 ∧ j < 1408 := by omega

theorem price (joint v c m : ℚ)
    (loss : joint ≤ 2648/10^9 + 200/199/65536 + v)
    (retry : 1408296267/430000000*v ≤
      200/199*m + 9607221/3010000*(19190611/32000000*v+c))
    (covered : c ≤ 173235438/10^9*v + 16568328/10^12) :
    (m ≤ 919375/10^9 → joint ≤ 1226906/10^9) ∧
    (m ≤ 977330/10^9 → joint ≤ 1298988/10^9) ∧
    (m ≤ 1415785/10^9 → joint ≤ 1844320/10^9) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith only [loss, retry, covered, h]

end PooledCost.FourOffsets
