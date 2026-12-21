import Pool.ClimbADiagonal
import Pool.MarkAltTools
import Pool.FewAltMass

namespace PairedLanes.ClimbA

open MarkAlt FewAlt

abbrev Statistic := Position → Position → Position → Position → ℕ

def total (f : Statistic) : ℕ :=
  ∑ a, ∑ b, ∑ c, ∑ d, weight a * weight b * weight c * weight d * f a b c d

def hit (b : Bool) : ℕ := if b then 1 else 0

theorem of_event (e : Event) :
    total (fun a b c d => hit (e a b c d)) = count e := by
  simp only [total, hit, count, mul_ite, mul_one, mul_zero]

theorem add_total (f g : Statistic) :
    total (fun a b c d => f a b c d + g a b c d) = total f + total g := by
  simp only [total, mul_add, Finset.sum_add_distrib]

theorem times_total (f : Statistic) (n : ℕ) :
    total (fun a b c d => f a b c d * n) = total f * n := by
  simp only [total, Finset.sum_mul, Nat.mul_assoc]

def triples (a b c d : Position) : ℕ :=
  hit (a == b && a == c) + hit (a == b && a == d) +
  hit (a == c && a == d) + hit (b == c && b == d)

def doubles (a b c d : Position) : ℕ :=
  hit (a == b && c == d) + hit (a == c && b == d) + hit (a == d && b == c)

def pairs (a b c d : Position) : ℕ :=
  hit (a == b) + hit (a == c) + hit (a == d) + hit (b == c) + hit (b == d) + hit (c == d)

theorem triples_total : total triples = 716800 := by
  have abc := three_eq
  have abd := (swap34 _).trans abc
  have acd := (swap23 _).trans abd
  have bcd := (swap12 _).trans acd
  unfold triples
  simp only [add_total, of_event, abc, abd, acd, bcd]

theorem doubles_total : total doubles = 519168 := by
  have ab := two_pairs
  have ac := (swap23 _).trans ab
  have ad := (swap34 _).trans ac
  unfold doubles
  simp only [add_total, of_event, ab, ac, ad]

theorem pairs_total : total pairs = 125239296 := by
  have ab := pair
  have ac := (swap23 _).trans ab
  have ad := (swap34 _).trans ac
  have bc := (swap12 _).trans ac
  have bd := (swap12 _).trans ad
  have cd := (swap23 _).trans bd
  unfold pairs
  simp only [add_total, of_event, ab, ac, ad, bc, bd, cd]

end PairedLanes.ClimbA
