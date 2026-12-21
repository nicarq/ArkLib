import Pool.MarkAltTools
import Pool.MarkAltMass

namespace PairedLanes

namespace MarkAlt

theorem add_cap {f g : Event} {u v : ℕ} (hf : count f ≤ u) (hg : count g ≤ v) :
    count (fun a b c d => f a b c d || g a b c d) ≤ u + v :=
  (count_union f g).trans (Nat.add_le_add hf hg)

theorem marked_union : count marked ≤ 171114496 := by
  have s12 {f : Event} {m : ℕ} (h : count f ≤ m) := (swap12 f).trans_le h
  have s23 {f : Event} {m : ℕ} (h : count f ≤ m) := (swap23 f).trans_le h
  have s34 {f : Event} {m : ℕ} (h : count f ≤ m) := (swap34 f).trans_le h
  have ab := pair.le
  have ac := s23 ab
  have ad := s34 ac
  have bc := s12 ac
  have bd := s12 ad
  have cd := s23 bd
  have pairs := add_cap (add_cap (add_cap (add_cap (add_cap ab ac) ad) bc) bd) cd
  have abc := triple.le
  have abd := s34 abc
  have cdb := s23 (s34 (s12 (s23 abd)))
  have cda := s12 cdb
  unfold marked
  simp only [Bool.and_or_distrib_left]
  exact add_cap (add_cap pairs (add_cap abc abd)) (add_cap cda cdb)

end MarkAlt

theorem marked_alt : count marked ≤ 186253312 :=
  MarkAlt.marked_union.trans (by decide)

end PairedLanes
