import Pool.Energy
import Pool.Frequency

namespace FourWord.Energy

abbrev PrimeField := ZMod 4294967197

def ValidParts (s : Fin 1024 → Fin 128 → PrimeField) (c : Colors) : Prop :=
  let _ : Fact (Nat.Prime 4294967197) := ⟨Physical.prime⟩
  ∀ a r, (Finset.univ.filter fun p => c a p = r).card = 4 ∧
    ∀ v : Position → PrimeField,
      (∀ p, v p ≠ 0 → c a p = r ∧ Active (space (extract s a)) p) →
      (∃ p, v p ≠ 0) → ∃ j, Frequency.pairing v (row (extract s a) j) ≠ 0

theorem block (s : Fin 1024 → Fin 128 → PrimeField) :
    ∃ c : Colors, ValidParts s c ∧
    ∀ (d : Fin 128 → Planes) (f : Planes → ℚ), ConvexOn ℚ Set.univ f →
      f (total d) ≤ ∑ b : Part, share b * f (subtotal c d b) := by
  choose c hc using Physical.actual s
  refine ⟨c, ?_, combine c⟩
  unfold ValidParts
  intro inst a r
  exact ⟨(hc a r).1, Frequency.detected _ _ (hc a r).2⟩

end FourWord.Energy
