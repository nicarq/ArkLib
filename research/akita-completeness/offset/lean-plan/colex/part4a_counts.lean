section Counts

/-- The binomial coefficient in a form the kernel evaluates quickly. -/
def chooseD (a k : ℕ) : ℕ := a.descFactorial k / k.factorial

theorem chooseD_eq (a k : ℕ) : chooseD a k = a.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial a k).symm

/-- The number of ranks below `2^98` whose support holds position `k` (`budget.PI` times `2^98`):
all of a cylinder that fixes `k`, and `C(a − 1, kk − 1)` of a cylinder with `k` free. -/
def inclCount (k : ℕ) : ℕ :=
  (cyls.map fun c => (if k ∈ c.fx then chooseD c.a c.kk else 0) +
    (if k < c.a then chooseD (c.a - 1) (c.kk - 1) else 0)).sum

theorem card_powersetCard_mem {α : Type*} [DecidableEq α] (s : Finset α) (k : α) (hk : k ∈ s)
    (m : ℕ) : #((powersetCard (m + 1) s).filter fun A => k ∈ A) = (#s - 1).choose m := by
  have hni : k ∉ s.erase k := notMem_erase k s
  conv_lhs => rw [← insert_erase hk, powersetCard_succ_insert hni, filter_union]
  have h1 : (powersetCard (m + 1) (s.erase k)).filter (fun A => k ∈ A) = ∅ :=
    filter_eq_empty_iff.mpr fun A hA hkA => hni ((mem_powersetCard.mp hA).1 hkA)
  have h2 : ((powersetCard m (s.erase k)).image (insert k)).filter (fun A => k ∈ A) =
      (powersetCard m (s.erase k)).image (insert k) :=
    filter_true_of_mem fun A hA => by
      obtain ⟨B, -, rfl⟩ := mem_image.mp hA
      exact mem_insert_self k B
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem hk]
  intro A hA B hB hAB
  have hA' : k ∉ A := fun h => hni ((mem_powersetCard.mp hA).1 h)
  have hB' : k ∉ B := fun h => hni ((mem_powersetCard.mp hB).1 h)
  have hAB' : insert k A = insert k B := hAB
  rw [← erase_insert hA', ← erase_insert hB', hAB']

theorem cyls_kk_pos : ∀ c ∈ cyls, 1 ≤ c.kk := by decide

/-- **The inclusion counts.** Position `k` lies in the support of exactly `inclCount k` of the
first `2^98` ranks, so `π_k = inclCount k / 2^98`. -/
theorem incl_count (k : Fin 128) :
    ∑ r ∈ range (2 ^ 98), (if k ∈ colexSet 128 31 r then 1 else 0) = inclCount k.val := by
  rw [colex_first_ranks fun S => if k ∈ S then 1 else 0]
  unfold inclCount
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  obtain ⟨-, -, -, -, -, h4⟩ := cyls_valid c hc
  have hfree := card_free c hc
  by_cases hfx : k.val ∈ c.fx
  · have hk : k ∈ c.fixed := by simp [Cyl.fixed, hfx]
    have hlt : ¬ k.val < c.a := not_lt.mpr (h4 _ hfx).1
    simp only [hfx, hlt, ↓reduceIte, add_zero, mem_union, hk, true_or, sum_const, smul_eq_mul,
      mul_one, card_powersetCard, hfree, chooseD_eq]
  · have hk : k ∉ c.fixed := by simp [Cyl.fixed, hfx]
    by_cases hlt : k.val < c.a
    · have hkf : k ∈ c.free := by simp [Cyl.free, hlt]
      obtain ⟨m, hm⟩ : ∃ m, c.kk = m + 1 := ⟨c.kk - 1, by have := cyls_kk_pos c hc; omega⟩
      simp only [hfx, hlt, ↓reduceIte, zero_add, mem_union, hk, false_or, chooseD_eq]
      rw [← card_filter, hm, card_powersetCard_mem _ k hkf, hfree, Nat.add_sub_cancel]
    · have hkf : ∀ A ∈ c.free.powersetCard c.kk, k ∉ A := fun A hA hkA => by
        have := (mem_powersetCard.mp hA).1 hkA
        simp [Cyl.free] at this
        exact hlt this
      simp only [hfx, hlt, ↓reduceIte, add_zero, mem_union, hk, false_or]
      exact sum_eq_zero fun A hA => by simp [hkf A hA]

/-- The inclusion probability of position `k` under the support law `TopRows.suppE`. -/
theorem suppE_mem (k : Fin 128) :
    suppE (fun S => if k ∈ S then 1 else 0) = (inclCount k.val : ℝ) / 2 ^ 98 := by
  rw [← colex_first_ranks_suppE, ← incl_count k]
  push_cast
  rfl

