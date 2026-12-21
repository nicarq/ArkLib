import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs

namespace PairedLanes

-- pairedlanes/readings.md:36-37
abbrev Position := Fin 16 × Fin 8

-- fewlanes/moments.md:68-73
def weight (x : Position) : ℕ := if x.1.val % 4 = 0 then 1 else 2

-- pairedlanes/readings.md:147-151
def parity (x : Position) : ℕ := x.2.val % 2

-- pairedlanes/readings.md:44-48, pairedlanes/readings.py:121-134
def opposite (x y : Position) : Bool :=
  parity x == parity y && (x.1.val + 8) % 16 == y.1.val

-- pairedlanes/readings.md:44-48,147-158
def exceptional (a b c d : Position) : Bool :=
  (opposite a b && opposite c d && parity a != parity c) ||
  (opposite a c && opposite b d && parity a != parity b) ||
  (opposite a d && opposite b c && parity a != parity b)

-- pairedlanes/opening.md:125-130
def marked (a b c d : Position) : Bool :=
  a == b || a == c || a == d || b == c || b == d || c == d ||
  (a.1 == b.1 && (a.1 == c.1 || a.1 == d.1)) ||
  (c.1 == d.1 && (c.1 == a.1 || c.1 == b.1))

-- pairedlanes/opening.md:176-182
def few (a b c d : Position) : Bool :=
  decide (({a, b, c, d} : Finset Position).card ≤ 2)

-- pairedlanes/opening.md:184-187
def split (a b c d : Position) : Bool :=
  parity a + parity b + parity c + parity d == 2

-- fewlanes/moments.md:17-21,68-73,147-154
def count (event : Position → Position → Position → Position → Bool) : ℕ :=
  ∑ a, ∑ b, ∑ c, ∑ d, if event a b c d then weight a * weight b * weight c * weight d else 0

-- pairedlanes/totals_mean.py:45, pairedlanes/opening.md:184-186
def tripleRate : ℚ := 16^3 / (2 * 18000000) + 1 / 469000

-- pairedlanes/totals_mean.py:46, pairedlanes/opening.md:186-187
def pairsRate : ℚ := 86^2 / 18000000 + 2 / 6100

-- pairedlanes/opening.md:163-192, pairedlanes/totals_mean.py:43-48 before union bounds and max
def allowance (exceptions marks fewPositions splits : ℕ) : ℚ :=
  let total : ℚ := 224^4
  (exceptions + 15 / 1000 * (marks : ℚ) + 12 / 1000 * (fewPositions : ℚ) +
    tripleRate * (total - splits) + pairsRate * splits) / total

-- pairedlanes/totals_mean.py:47-48,57
def Goal (ppb : ℕ) : Prop :=
  allowance (count exceptional) (count marked) (count few) (count split) ≤ (ppb : ℚ) / 10^9

end PairedLanes
