import Pool.CounterTriple
import Pool.CounterQuad
import Pool.ClimbARepeats

namespace PairedLanes.Counter

open ClimbA MarkAlt

theorem marked_identity (a b c d : Position) :
    hit (marked a b c d) = hit (repeated a b c d) + hit (three a b c d) +
      hit (three a b d c) + hit (three a c d b) + hit (three b c d a) + hit (four a b c d) := by
  simp only [hit, marked, repeated, three, four, ClimbB.fresh, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    Finset.mem_sdiff, mem_row, Finset.mem_insert, Finset.mem_singleton]
  grind (splits := 20) only

theorem marked_mass : count marked = 151623424 := by
  have abc := three_count
  have abd := (swap34 _).trans abc
  have acd := (swap23 _).trans abd
  have bcd := (swap12 _).trans acd
  have mass := congrArg total (funext fun a => funext fun b => funext fun c =>
    funext fun d => marked_identity a b c d)
  simp only [add_total, of_event, repeated_count, abc, abd, acd, bcd, four_count] at mass
  exact mass

end PairedLanes.Counter
