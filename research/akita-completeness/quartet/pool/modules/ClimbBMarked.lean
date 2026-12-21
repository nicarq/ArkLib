import Pool.ClimbARepeats
import Pool.ClimbBOutside
import Pool.ClimbBWithin

namespace PairedLanes.ClimbB

open ClimbA MarkAlt

theorem marked_partition (a b c d : Position) :
    hit (marked a b c d) =
      hit (repeated a b c d) + hit (withinRow a b c d) +
      hit (outside a b c d) + hit (outside a b d c) +
      hit (outside a c d b) + hit (outside b c d a) := by
  simp only [hit, marked, repeated, withinRow, outside, fresh, remaining,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  grind (splits := 20) only

theorem marked_mass : count marked = 151623424 := by
  have abc := outside_mass
  have abd := (swap34 _).trans abc
  have acd := (swap23 _).trans abd
  have bcd := (swap12 _).trans acd
  have balance := congrArg total (funext fun a => funext fun b => funext fun c =>
    funext fun d => marked_partition a b c d)
  simpa only [add_total, of_event, repeated_count, within_mass, abc, abd, acd, bcd] using balance

end PairedLanes.ClimbB
