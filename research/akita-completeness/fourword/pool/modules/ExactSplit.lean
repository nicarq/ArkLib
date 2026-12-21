import Pool.GroupSize
import Pool.Together
import Pool.Obstruction
import Pool.FieldValue

namespace FourWord.Referee

theorem threshold (k : ℕ) : Goal k ↔ 2 ≤ k := by
  constructor
  · intro hk
    by_contra! bad
    exact Isolated.impossible_1 (monotone hk (by omega))
  · exact monotone Together.bound_2

end FourWord.Referee

namespace FourWord.Physical

theorem actual (s : Fin 1024 → Fin 128 → ZMod 4294967197) (a : Fin 16) :
    let _ : Fact (Nat.Prime 4294967197) := ⟨prime⟩
    ∃ c : Position → Fin 2, ∀ r : Fin 2,
      (Finset.univ.filter fun p => c p = r).card = 4 ∧
        Free (space (extract s a)) (fun p => c p = r) := by
  intro inst
  exact Referee.allowed (Together.bound_2 nonsquare (extract s a))

theorem physical_lower (s : Fin 1024 → Fin 128 → ZMod 4294967197) :
    let _ : Fact (Nat.Prime 4294967197) := ⟨prime⟩
    extract s 2 = Isolated.line (fun i => s i 66) →
    s 0 66 = 0 → s 32 66 = -3 → ¬ Split (space (extract s 2)) 1 := by
  intro inst h hz ht
  rw [h]
  apply Isolated.no_single_part _ 32
  rw [ht, hz]
  decide

end FourWord.Physical
