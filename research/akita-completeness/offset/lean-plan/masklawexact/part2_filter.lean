namespace AkitaOffset

namespace C1

/-! ## 2. The outer set of the model is the outer level set of `Filter.lean` -/

section Translate

theorem evalOdd_eq (c : Fin 128 → ℤ) (k : Fin 128) :
    evalOdd c k = AkitaFilter.eval c (AkitaFilter.oddRoot 128 k.val) := by
  unfold evalOdd AkitaFilter.eval AkitaFilter.oddRoot
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem outer_iff (c : Fin 128 → ℤ) : Outer c ↔ AkitaFilter.Spectral (· ≤ 13) c := by
  rw [AkitaFilter.spectral_iff]
  exact forall_congr' fun k => by rw [evalOdd_eq]

theorem shell31_iff (c : Fin 128 → ℤ) : Shell31 c ↔ AkitaFilter.IsShell 31 c := by
  unfold Shell31 AkitaFilter.IsShell
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> convert h

/-- The accepted masks of the exact filter: the outer level set `O = {ρ ≤ 13}` of the shell. -/
def outerMasks : Finset (Fin 128 → ℤ) := AkitaFilter.outerSet 128

/-- **The translation.** `Filter.lean`'s `outerSet` is the model's `Shell31 ∧ Outer`. -/
theorem mem_outerMasks (c : Fin 128 → ℤ) : c ∈ outerMasks ↔ Shell31 c ∧ Outer c := by
  unfold outerMasks AkitaFilter.outerSet AkitaFilter.outer
  rw [AkitaFilter.mem_level, shell31_iff, outer_iff]

theorem outerSet_cross {d : ℕ} [NeZero d] (hd : d = 128) {i j : Fin d} (hij : i ≠ j) :
    ∑ c ∈ AkitaFilter.outerSet d, c i * c j = 0 :=
  AkitaFilter.sum_mul_eq_zero (e := 7) (by rw [hd]; norm_num)
    (AkitaFilter.level_invariant 31 (· ≤ 13)) hij

theorem outerSet_diag {d : ℕ} [NeZero d] (hd : d = 128) (i : Fin d) :
    128 * ∑ c ∈ AkitaFilter.outerSet d, c i ^ 2 = #(AkitaFilter.outerSet d) * 31 := by
  have h := AkitaFilter.card_mul_sum_sq (AkitaFilter.level_invariant (d := d) 31 (· ≤ 13))
    (w := ((31 : ℕ) : ℤ)) (fun c hc => AkitaFilter.level_energy c hc) i
  rw [show (d : ℤ) = 128 by rw [hd]; norm_num] at h
  unfold AkitaFilter.outerSet AkitaFilter.outer
  exact_mod_cast h

/-- **Isotropy of the accepted set.** The outer level set is closed under the signed coordinate
permutations (`AkitaFilter.level_invariant`), so it has mean zero and second-moment matrix
`(31/128)·Id`. -/
theorem outerMasks_isotropic : Isotropic outerMasks where
  mean i := AkitaFilter.sum_coord_eq_zero (AkitaFilter.level_invariant 31 (· ≤ 13)) i
  cross _ _ hij := outerSet_cross rfl hij
  diag i := outerSet_diag rfl i

/-- The acceptance rate of the exact filter is at least `12/25` (`AkitaFilter.alpha`, since the
inner set lies in the outer set). -/
theorem accFloor_le_outerMasks : AkitaFilter.accFloor ≤ #outerMasks :=
  AkitaFilter.accFloor_le (d := 128) rfl
    ⟨AkitaFilter.innerSet_subset_outerSet, subset_refl _⟩

theorem accFloor_pos : 0 < AkitaFilter.accFloor := by decide +kernel

theorem outerMasks_nonempty : outerMasks.Nonempty :=
  card_pos.mp (lt_of_lt_of_le accFloor_pos accFloor_le_outerMasks)

end Translate

end C1

end AkitaOffset
