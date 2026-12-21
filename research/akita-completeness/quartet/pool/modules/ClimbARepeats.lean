import Pool.ClimbAIncidence

namespace PairedLanes.ClimbA

def repeated (a b c d : Position) : Bool :=
  a == b || a == c || a == d || b == c || b == d || c == d

theorem repeated_identity (a b c d : Position) :
    hit (repeated a b c d) + (triples a b c d * 2 + doubles a b c d) =
    pairs a b c d + hit (diagonal a b c d) * 6 := by
  simp only [hit, repeated, triples, doubles, pairs, diagonal,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  grind only

theorem repeated_count : count repeated = 123295936 := by
  have balance := congrArg total (funext fun a => funext fun b => funext fun c =>
    funext fun d => repeated_identity a b c d)
  simp only [add_total, times_total, of_event, triples_total, doubles_total, pairs_total,
    diagonal_count] at balance
  exact Nat.add_right_cancel (balance.trans (by rfl))

end PairedLanes.ClimbA
