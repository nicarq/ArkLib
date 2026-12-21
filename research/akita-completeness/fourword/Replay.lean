import Statement
import Mathlib.Data.Rat.Cast.Order

open FourWord

private def check (line : String) : IO Unit := do
  let some nums := ((line.trimAscii.toString.splitOn " ").mapM String.toInt?) |
    throw (IO.userError "expected a signed integer")
  let v := nums.toArray
  unless v.size = 290 do throw (IO.userError "wrong row size")
  unless 0 ≤ v[0]! && v[0]! < 16 && 0 < v[1]! && v[1]! < 1024 do
    throw (IO.userError "invalid vertex or residue")
  let a := Fin.ofNat 16 v[0]!.toNat
  let h := Fin.ofNat 1024 v[1]!.toNat
  let s : Fin 1024 → Fin 128 → ℚ := fun i j =>
    (v[2 + (if i = h then 128 else 0) + j.val]! : ℚ)
  for k in List.finRange 4 do
    let x := row (extract s a) (h,k)
    for j in List.finRange 4 do
      for b in [false, true] do
        let target : ℚ := v[258 + 8*k.val + 2*j.val + b.toNat]!
        unless read x (b,j) = target do throw (IO.userError "orientation mismatch")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "pass the comparison file")
  let cases ← IO.FS.lines path
  unless cases.size = 1440 do throw (IO.userError "missing case")
  cases.forM check
  IO.println s!"{cases.size} projected rows, {cases.size * 32} exact entries agree"
