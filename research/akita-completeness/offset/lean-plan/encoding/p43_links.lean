namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## Links to the other slices -/

/-- `Facts` from the form in which `Terminal.lean` and `Filter.lean` state isotropy: the cross
moments vanish and the diagonal second moment is `31/128`. -/
theorem facts_of_isotropic {I : Finset (Fin 128 → ℤ)} (hsub : I ⊆ shell 128 31)
    (hneg : ∀ c ∈ I, -c ∈ I) (hmass : 12 * #(shell 128 31) ≤ 25 * #I)
    (cross : ∀ i j, i ≠ j → ∑ c ∈ I, c i * c j = 0)
    (diag : ∀ i, 128 * ∑ c ∈ I, c i ^ 2 = #I * 31) : Facts I := by
  refine ⟨hsub, hneg, hmass, fun x => le_of_eq ?_⟩
  have hm : ∀ i j, ∑ c ∈ I, ((c i : ℤ) : ℝ) * (c j : ℝ) =
      if i = j then (#I : ℝ) * (31 / 128) else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      have h1 := congrArg (Int.cast : ℤ → ℝ) (diag i)
      push_cast at h1
      rw [itePos rfl]
      have e : ∑ c ∈ I, ((c i : ℤ) : ℝ) * (c i : ℝ) = ∑ c ∈ I, ((c i : ℤ) : ℝ) ^ 2 :=
        sum_congr rfl fun c _ => by ring
      rw [e]
      linarith
    · have h1 := congrArg (Int.cast : ℤ → ℝ) (cross i j h)
      push_cast at h1
      rw [iteNeg h]
      exact h1
  have e1 : ∀ c : Fin 128 → ℤ, (∑ i, x i * (c i : ℝ)) ^ 2 =
      ∑ i, ∑ j, x i * x j * ((c i : ℝ) * (c j : ℝ)) := fun c => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [e1]
  rw [sum_comm]
  have e2 : ∀ i, ∑ c ∈ I, ∑ j, x i * x j * ((c i : ℝ) * (c j : ℝ)) =
      x i ^ 2 * ((#I : ℝ) * (31 / 128)) := fun i => by
    rw [sum_comm]
    simp only [← mul_sum, hm, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    ring
  simp only [e2]
  rw [← sum_mul]
  ring

theorem uPr_le_add3 {α : Type} [Fintype α] {A B C D : α → Prop}
    (h : ∀ a, A a → B a ∨ C a ∨ D a) : uPr α A ≤ uPr α B + uPr α C + uPr α D := by
  simp only [uPr_card]
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : univ.filter A ⊆ univ.filter B ∪ univ.filter C ∪ univ.filter D := fun a => by
    simp only [mem_filter, mem_univ, true_and, mem_union]
    intro ha
    rcases h a ha with hb | hc | hd
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr hc)
    · exact Or.inr hd
  have h1 := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  exact_mod_cast h1

/-- **One L4 attempt, split as `completeness.md` Section 7 splits it**: an attempt that is not
admitted has no eight inner masks, or has them and breaks the cap, or has them and leaves the
range; the last event is charged `ε(E(S_4))`. -/
theorem not_adm4_le {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ¬ adm4 F bl s a) ≤
      uPr (At 4) (fun a => ¬ ∃ m, poolMasks F 8 a.1 = some m ∧ ∀ r, Inner (m r)) +
        uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
          ¬ normSq (z4 bl s m) ≤ 776026197) + eps (E4 bl s) := by
  refine (uPr_le_add3 fun a ha => ?_).trans (add_le_add (le_refl _) (encoding_charge hI hP bl s hs))
  by_cases hG : ∃ m, poolMasks F 8 a.1 = some m ∧ ∀ r, Inner (m r)
  · obtain ⟨m, hm, hin⟩ := hG
    by_cases hc : normSq (z4 bl s m) ≤ 776026197
    · exact Or.inr (Or.inr ⟨m, hm, hin, fun hr => ha ⟨m, hm, hc, hr⟩⟩)
    · exact Or.inr (Or.inl ⟨m, hm, hin, hc⟩)
  · exact Or.inl hG

end C1

end AkitaOffset
