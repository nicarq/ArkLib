import Statement
import Lean.Data.Json
import Mathlib.Tactic.NormNum

open PooledCost

structure Reading where
  images : Array (Array Nat)
  rest : Array (Array Nat)
  passing : Array Bool
  numerator : Int
  denominator : Nat
  deriving Lean.FromJson

structure Trial where
  cost : Array Nat
  cell : Array (Array Nat)
  cases : Array Reading
  deriving Lean.FromJson

def four : Raw 4 where
  mass _ := 1 / 4
  nonneg _ := by norm_num
  total := by simp

def oneHistory (h : Prefix 4) : Reached 1 4 where
  mass _ := 3 / 7
  nonneg _ := by norm_num
  total := by simp; norm_num
  history _ := h

def showRat (x : ℚ) : String := s!"{x.num}/{x.den}"

def row {n : Nat} (f : Fin n → String) : String :=
  String.intercalate " " (List.ofFn f)

def replay (t : Tariff) (v : Reading) : IO Unit := do
  let e : Energy 4 := {
    raw := four
    image := fun j k => v.images[j.val]![k.val]!
    other := fun i j => v.rest[i.val]![j.val]!
    centered := (v.numerator : ℚ) / v.denominator
    pass := fun i => v.passing[i.val]!
  }
  let h := priced t e
  IO.println (row fun j => toString (h.W j))
  for i in List.finRange 4 do
    IO.println (row fun j => toString (h.C i j))
  let z := fun i => min (pooled h i) (allowance h / 2)
  let fields := [V h, h.xD, multiplier h.xD, allowance h, credit h,
    mean four (proposal h), mean four (pooled h), variance four (pooled h),
    response h, expected (oneHistory h), charge 250000000 h z]
  IO.println (String.intercalate " " (fields.map showRat))
  IO.println (row fun i => showRat (proposal h i))
  IO.println (row fun i => showRat (pooled h i))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Pass a trial file")
  let data ← IO.FS.readFile file
  let v : Trial ← IO.ofExcept (Lean.Json.parse data >>= Lean.fromJson?)
  let t : Tariff := ⟨fun i => v.cost[i]!, fun i e => v.cell[i.val]![e]!⟩
  for reading in v.cases do replay t reading
