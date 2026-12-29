import Roots
import StockSource
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold

open Finset

namespace AkitaOriginal.Stock

def level : ℕ → Level
  | 0 => root
  | 1 => one
  | 2 => two
  | 3 => three
  | 4 => four
  | 5 => five
  | _ => terminal

def drawCount : ℕ → ℕ
  | 4 => 172
  | 5 => 165
  | 6 => 151
  | h => (level h).blocks

def bits (h : ℕ) : ℕ := if h = 0 then 128 else if h < 4 then 129 else 130

abbrev Attempt (h : ℕ) := Fin (drawCount h) → Fin (2 ^ bits h)

def unrank (n : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | k + 1, r =>
    let i := ((range n).filter fun j => j.choose (k + 1) ≤ r).sup id
    insert i (unrank n k (r - i.choose (k + 1)))

def slot (s : Finset ℕ) (i : ℕ) : ℕ := (s.filter (· < i)).card

def sign (r i : ℕ) : ℤ := if r.testBit i then -1 else 1

def rootMask (r : ℕ) : Vector := fun i =>
  let rank := r / 2 ^ 41
  let ones := unrank 64 31 (rank % Nat.choose 64 31)
  let twos := unrank 33 10 (rank / Nat.choose 64 31)
  let j := i - slot ones i
  if i ∈ ones then sign r (slot ones i)
  else if j ∈ twos then 2 * sign r (31 + slot twos j) else 0

def laterMask (r : ℕ) : Vector := fun i =>
  let s := unrank 128 31 (r / 2 ^ 31)
  if i ∈ s then sign r (slot s i) else 0

def projection (c : Vector) (k : ℕ) (imaginary : Bool) : ℤ :=
  ∑ j ∈ range 128,
    let t := ((2 * k + 1) * j) % 256
    let index := if imaginary then (320 - t) % 256 else t
    c j * cosTable[index]?.getD 0

def accepted (r : ℕ) : Prop :=
  r / 2 ^ 31 < Nat.choose 128 31 ∧
  ∀ k ∈ range 64,
    ((projection (laterMask r) k false).natAbs + 31) ^ 2 +
    ((projection (laterMask r) k true).natAbs + 31) ^ 2 ≤ (13 * 2 ^ 48 : ℕ) ^ 2

instance (r : ℕ) : Decidable (accepted r) := by unfold accepted; infer_instance

def masks {h : ℕ} (a : Attempt h) : Option Mask :=
  let candidates := (List.ofFn a).map Fin.val
  let admitted := if h < 4 then candidates else candidates.filter (fun r => decide (accepted r))
  if (level h).blocks ≤ admitted.length then
    some (fun i => (if h = 0 then rootMask else laterMask) (admitted[i]?.getD 0))
  else none

def inRange (n : ℕ) (lo hi : ℤ) (z : Vector) : Prop :=
  ∀ i ∈ range n, lo ≤ z i ∧ z i ≤ hi

def energy (n : ℕ) (z : Vector) : ℤ := ∑ i ∈ range n, z i ^ 2

def zigzag (v : ℤ) : ℕ := if 0 ≤ v then (2 * v).toNat else (-2 * v - 1).toNat

def riceBytes (z : Vector) : ℕ :=
  ((∑ i ∈ range 16384, (9 + zigzag (z i) / 256)) + 7) / 8

def admits : ℕ → Vector → Prop
  | 0, z => inRange (2560 * 2048) (-149796) 112347 z
  | 1, z => inRange (256 * 2048) (-2184) 1911 z
  | 2, z => inRange (1024 * 128) (-2184) 1911 z
  | 3, z => inRange (512 * 128) (-528) 495 z
  | 4, z => inRange (256 * 128) (-2080) 2015 z ∧ energy 32768 z ≤ 776026197
  | 5, z => inRange (128 * 128) (-2080) 2015 z ∧ energy 16384 z ≤ 1457283367
  | _, z => inRange 16384 (-32768) 32767 z ∧ energy 16384 z ≤ 1135350370 ∧ riceBytes z ≤ 24576

noncomputable def trial {h : ℕ} (x : Vector) (a : Attempt h) : Option Mask :=
  open scoped Classical in
  (masks a).bind fun m => if admits h (response (level h) x m) then some m else none

end AkitaOriginal.Stock
