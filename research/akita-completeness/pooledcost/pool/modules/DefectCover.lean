import Pool.PivotSigns
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

namespace PooledCost.DefectCover

open Finset

variable {X I : Type} {k : ℕ}

theorem incidence (s : Finset X) (m : Finset I) (hit : X → I → Prop)
    [∀ x i, Decidable (hit x i)] (c u : ℕ)
    (covers : ∀ x ∈ s, c ≤ (m.filter (hit x)).card)
    (capacity : ∀ i ∈ m, (s.filter (fun x => hit x i)).card ≤ u) :
    s.card * c ≤ m.card * u := by
  have count : ∑ x ∈ s, (m.filter (hit x)).card =
      ∑ i ∈ m, (s.filter (fun x => hit x i)).card := by
    simp only [card_filter]
    exact sum_comm
  have a : ∑ _ ∈ s, c ≤ ∑ x ∈ s, (m.filter (hit x)).card := sum_le_sum covers
  have b : ∑ i ∈ m, (s.filter (fun x => hit x i)).card ≤ ∑ _ ∈ m, u := sum_le_sum capacity
  rw [count] at a
  simpa only [sum_const, smul_eq_mul] using a.trans b

theorem ternary (s : Finset X) (m : Finset I) (hit : X → I → Prop)
    [∀ x i, Decidable (hit x i)] (c : ℕ)
    (record : I → X → Fin k → Fin 3)
    (covers : ∀ x ∈ s, c ≤ (m.filter (hit x)).card)
    (unique : ∀ i ∈ m, Set.InjOn (record i) ↑(s.filter (fun x => hit x i))) :
    s.card * c ≤ m.card * 3^k := by
  apply incidence s m hit c _ covers
  intro i hi
  have hu : Set.MapsTo (record i) ↑(s.filter (fun x => hit x i)) ↑(univ : Finset (Fin k → Fin 3)) :=
    fun _ _ => mem_univ _
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
    card_le_card_of_injOn (record i) hu (unique i hi)

end PooledCost.DefectCover
