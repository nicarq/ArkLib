import ShellData

open Finset AkitaFilter

namespace ShellBound

theorem cover : checkCover 10000 pos neg points = true := by decide +kernel

theorem tail : checkCover 10000 pos (addConst den neg) high = true := by decide +kernel

theorem rowZero : checkRow0 es (Nat.factorial 120) 60 = true := by decide +kernel

theorem powers : checkB ps 128 (Nat.factorial 120) 31 60 = true := by decide +kernel

theorem newton : checkTable es ps (Nat.factorial 120) 31 60 = true := by decide +kernel

theorem extraction : checkMom es radial (Nat.factorial 120) 31 60 = true := by decide +kernel

theorem integrated : 20 * (128 * dotN pos radial) ≤
    2 * den * (7 * (Nat.choose 128 31 * 2 ^ 31)) + 20 * (128 * dotN neg radial) := by
  decide +kernel

theorem lengths : neg.length = pos.length ∧ (addConst den neg).length = pos.length ∧
    pos.length = radial.length ∧ radial.length = 61 := by decide +kernel

#print axioms newton
#print axioms integrated

end ShellBound
