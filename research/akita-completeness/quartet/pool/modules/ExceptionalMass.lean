import Pool.ExceptionalParity
import Pool.MarkAltTools

namespace PairedLanes

namespace ExceptionalPairs

def pairing (a b c d : Position) : Bool :=
  opposite a b && opposite c d && parity a != parity c

theorem pairing_mass : count pairing = 1384448 := by
  let different (x y : ℕ) : ℕ := if x = y then 0 else 1
  have term (a b c d : Position) :
      (if pairing a b c d then weight a * weight b * weight c * weight d else 0) =
      pair a b * (pair c d * different (parity a) (parity c)) := by
    by_cases h : opposite a b <;> by_cases k : opposite c d <;>
      by_cases e : parity a = parity c <;> simp [h, k, e, pairing, pair, different, Nat.mul_assoc]
  have inner (x : ℕ) :
      (∑ c, ∑ d, pair c d * different x (parity c)) =
      832 * (different x 0 + different x 1) := sum_pair (different x)
  simp only [count, term, ← Finset.mul_sum, inner]
  rw [sum_pair (fun x => 832 * (different x 0 + different x 1))]
  simp [different]

theorem count_disjoint (f g : MarkAlt.Event) (h : ∀ a b c d, f a b c d → ¬ g a b c d) :
    count (fun a b c d => f a b c d || g a b c d) = count f + count g := by
  have point (a b c d : Position) (w : ℕ) :
      (if f a b c d || g a b c d then w else 0) =
        (if f a b c d then w else 0) + (if g a b c d then w else 0) := by
    by_cases hf : f a b c d
    · simp [hf, h a b c d hf]
    · simp [hf]
  simp only [count, point, Finset.sum_add_distrib]

theorem union_mass {f g : MarkAlt.Event} {m n : ℕ} (hf : count f = m) (hg : count g = n)
    (h : ∀ a b c d, f a b c d → ¬ g a b c d) :
    count (fun a b c d => f a b c d || g a b c d) = m + n :=
  (count_disjoint f g h).trans (congrArg₂ (· + ·) hf hg)

end ExceptionalPairs

open ExceptionalPairs

theorem exception_mass : count exceptional = 4153344 := by
  have ab := pairing_mass
  have ac := (MarkAlt.swap23 pairing).trans ab
  have ad := (MarkAlt.swap34 (fun a b c d => pairing a c b d)).trans ac
  have first := union_mass ab ac (by
    intro a b c d
    simp only [pairing, opposite, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    grind)
  exact union_mass first ad (by
    intro a b c d
    simp only [pairing, opposite, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    grind)

end PairedLanes
